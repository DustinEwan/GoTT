package ssaextract

import "github.com/DustinEwan/GoTT/internal/ir"

// The pinned-shape predicates below are dispatch sentinels, not certificate
// checks. They recognize the production CFG by graph roles rather than by SSA
// names or slice positions. The pinned validators remain responsible for the
// exact extracted order and source-bound identities.
//
// A matcher deliberately ignores unrelated registered values and unreachable
// blocks. If a production-like reachable core is present, dispatch fails closed
// to the pinned checker; the pinned checker will reject the extra structure.
// This avoids letting an appended unreachable block turn an erased production
// function back into synthetic IR.

func hasFSMPinnedShape(fn *ir.Function) bool {
	if !pinnedShapePreflight(fn) {
		return false
	}
	entry, _, condition, ok := pinnedShapeEntryBranch(fn)
	if !ok {
		return false
	}

	// Step has one phi/return merge and one single-jump arm. Either entry
	// successor may be the merge, so successor order is not part of the match.
	var merge *ir.Block
	var jumpBlock *ir.Block
	var phiInstruction *ir.Instruction
	for _, candidate := range entry.Successors {
		phi, _, ok := pinnedShapePhiReturnMerge(candidate)
		if !ok {
			continue
		}
		if merge != nil {
			return false
		}
		merge, phiInstruction = candidate, phi
	}
	if merge == nil {
		return false
	}
	for _, candidate := range entry.Successors {
		if candidate == merge {
			continue
		}
		if _, ok := pinnedShapeJumpArm(candidate, merge); !ok {
			return false
		}
		if jumpBlock != nil {
			return false
		}
		jumpBlock = candidate
	}
	if jumpBlock == nil {
		return false
	}

	// The false input comes directly from entry; the other parameter is the
	// value selected on the jump arm. Identify both by their graph roles, not
	// by fn.Values or parameter order.
	var sawFalse, sawEvent bool
	for _, input := range phiInstruction.Phi.Inputs {
		switch input.Block {
		case entry:
			if sawFalse || !pinnedShapeFalseConstant(input.Value) {
				return false
			}
			sawFalse = true
		case jumpBlock:
			if sawEvent || input.Value == nil || input.Value.Kind != ir.ValueParameter ||
				input.Value.Type != ir.TypeBool || input.Value == condition {
				return false
			}
			sawEvent = true
		default:
			return false
		}
	}
	return sawFalse && sawEvent
}

func hasBranchPinnedShape(fn *ir.Function) bool {
	if !pinnedShapePreflight(fn) {
		return false
	}
	entry, _, condition, ok := pinnedShapeEntryBranch(fn)
	if !ok {
		return false
	}

	// Toggle has a Not(value)/jump arm, a direct jump arm, and a shared
	// phi/return merge. Try both arm orientations and both successor orders;
	// only the graph roles determine which arm is which.
	matched := false
	for _, notBlock := range entry.Successors {
		notInstruction, merge, ok := pinnedShapeNotJumpArm(notBlock)
		if !ok {
			continue
		}
		value := notInstruction.Operands[0]
		if value == nil || value.Kind != ir.ValueParameter || value.Type != ir.TypeBool || value == condition {
			continue
		}
		for _, directBlock := range entry.Successors {
			if directBlock == notBlock {
				continue
			}
			directMerge, ok := pinnedShapeDirectJumpArm(directBlock)
			if !ok || directMerge != merge || merge == entry || merge == notBlock || merge == directBlock {
				continue
			}
			phiInstruction, _, ok := pinnedShapePhiReturnMerge(merge)
			if !ok || !pinnedShapePhiInputs(phiInstruction,
				pinnedShapePhiInput{block: notBlock, value: notInstruction.Result},
				pinnedShapePhiInput{block: directBlock, value: value}) {
				continue
			}
			if matched {
				// Ambiguous production-like matches are not a reason to relax
				// dispatch; fail closed by treating the graph as pinned.
				return true
			}
			matched = true
		}
	}
	return matched
}

func hasGuardPinnedShape(fn *ir.Function) bool {
	if !pinnedShapePreflight(fn) {
		return false
	}
	entry, _, pending, ok := pinnedShapeEntryBranch(fn)
	if !ok {
		return false
	}

	// Allow is an entry branch on pending with one false-return arm and one
	// active-return arm. Classify the arms by the returned value, independently
	// of successor and stored-block order.
	var falseBlock, activeBlock *ir.Block
	for _, block := range entry.Successors {
		returnInstruction, ok := pinnedShapeReturnArm(block)
		if !ok {
			return false
		}
		operand := returnInstruction.Operands[0]
		switch {
		case pinnedShapeFalseConstant(operand):
			if falseBlock != nil {
				return false
			}
			falseBlock = block
		case operand != nil && operand.Kind == ir.ValueParameter && operand.Type == ir.TypeBool && operand != pending:
			if activeBlock != nil {
				return false
			}
			activeBlock = block
		default:
			return false
		}
	}
	return falseBlock != nil && activeBlock != nil && falseBlock != activeBlock
}

func pinnedShapePreflight(fn *ir.Function) bool {
	return fn != nil && preflightRefinementFunction(fn) == nil
}

func pinnedShapeEntryBranch(fn *ir.Function) (*ir.Block, *ir.Instruction, *ir.Value, bool) {
	if fn == nil || fn.Entry == nil || len(fn.Entry.Instructions) != 1 || len(fn.Entry.Successors) != 2 {
		return nil, nil, nil, false
	}
	entry := fn.Entry
	branch := entry.Instructions[0]
	if branch == nil || branch.Op != ir.OpBranch || branch.Result != nil || branch.Phi != nil ||
		len(branch.Operands) != 1 || branch.Operands[0] == nil {
		return nil, nil, nil, false
	}
	condition := branch.Operands[0]
	if condition.Kind != ir.ValueParameter || condition.Type != ir.TypeBool {
		return nil, nil, nil, false
	}
	first, second := entry.Successors[0], entry.Successors[1]
	if first == nil || second == nil || first == entry || second == entry || first == second {
		return nil, nil, nil, false
	}
	return entry, branch, condition, true
}

// pinnedShapePhiReturnMerge recognizes the merge without assuming that phi is
// the first instruction. Translation and the pinned validators still enforce
// their own instruction-order rules.
func pinnedShapePhiReturnMerge(block *ir.Block) (*ir.Instruction, *ir.Instruction, bool) {
	if block == nil || len(block.Instructions) != 2 || len(block.Successors) != 0 {
		return nil, nil, false
	}
	var phiInstruction, returnInstruction *ir.Instruction
	for _, instruction := range block.Instructions {
		if instruction == nil {
			return nil, nil, false
		}
		switch instruction.Op {
		case ir.OpPhi:
			if phiInstruction != nil {
				return nil, nil, false
			}
			phiInstruction = instruction
		case ir.OpReturn:
			if returnInstruction != nil {
				return nil, nil, false
			}
			returnInstruction = instruction
		default:
			return nil, nil, false
		}
	}
	if phiInstruction == nil || returnInstruction == nil || phiInstruction.Result == nil ||
		phiInstruction.Result.Kind != ir.ValuePhi || phiInstruction.Result.Type != ir.TypeBool ||
		phiInstruction.Phi == nil || phiInstruction.Phi.Result != phiInstruction.Result ||
		len(phiInstruction.Operands) != 0 || len(phiInstruction.Phi.Inputs) != 2 ||
		returnInstruction.Result != nil || returnInstruction.Phi != nil ||
		len(returnInstruction.Operands) != 1 || returnInstruction.Operands[0] != phiInstruction.Result {
		return nil, nil, false
	}
	return phiInstruction, returnInstruction, true
}

func pinnedShapeJumpArm(block, merge *ir.Block) (*ir.Instruction, bool) {
	if block == nil || merge == nil || len(block.Instructions) != 1 || len(block.Successors) != 1 || block.Successors[0] != merge {
		return nil, false
	}
	instruction := block.Instructions[0]
	if instruction == nil || instruction.Op != ir.OpJump || instruction.Result != nil || instruction.Phi != nil || len(instruction.Operands) != 0 {
		return nil, false
	}
	return instruction, true
}

func pinnedShapeDirectJumpArm(block *ir.Block) (*ir.Block, bool) {
	if block == nil || len(block.Instructions) != 1 || len(block.Successors) != 1 || block.Successors[0] == nil {
		return nil, false
	}
	instruction := block.Instructions[0]
	if instruction == nil || instruction.Op != ir.OpJump || instruction.Result != nil || instruction.Phi != nil || len(instruction.Operands) != 0 {
		return nil, false
	}
	return block.Successors[0], true
}

func pinnedShapeNotJumpArm(block *ir.Block) (*ir.Instruction, *ir.Block, bool) {
	if block == nil || len(block.Instructions) != 2 || len(block.Successors) != 1 || block.Successors[0] == nil {
		return nil, nil, false
	}
	var notInstruction, jumpInstruction *ir.Instruction
	for _, instruction := range block.Instructions {
		if instruction == nil {
			return nil, nil, false
		}
		switch instruction.Op {
		case ir.OpNot:
			if notInstruction != nil {
				return nil, nil, false
			}
			notInstruction = instruction
		case ir.OpJump:
			if jumpInstruction != nil {
				return nil, nil, false
			}
			jumpInstruction = instruction
		default:
			return nil, nil, false
		}
	}
	if notInstruction == nil || jumpInstruction == nil || notInstruction.Result == nil ||
		notInstruction.Result.Kind != ir.ValueInstruction || notInstruction.Result.Type != ir.TypeBool ||
		notInstruction.Phi != nil || len(notInstruction.Operands) != 1 || notInstruction.Operands[0] == nil ||
		jumpInstruction.Result != nil || jumpInstruction.Phi != nil || len(jumpInstruction.Operands) != 0 {
		return nil, nil, false
	}
	return notInstruction, block.Successors[0], true
}

func pinnedShapeReturnArm(block *ir.Block) (*ir.Instruction, bool) {
	if block == nil || len(block.Instructions) != 1 || len(block.Successors) != 0 {
		return nil, false
	}
	instruction := block.Instructions[0]
	if instruction == nil || instruction.Op != ir.OpReturn || instruction.Result != nil || instruction.Phi != nil ||
		len(instruction.Operands) != 1 || instruction.Operands[0] == nil {
		return nil, false
	}
	return instruction, true
}

func pinnedShapeFalseConstant(value *ir.Value) bool {
	return value != nil && value.Kind == ir.ValueConstant && value.Type == ir.TypeBool &&
		value.Constant != nil && value.Constant.Type == ir.TypeBool && !value.Constant.Bool
}

type pinnedShapePhiInput struct {
	block *ir.Block
	value *ir.Value
}

func pinnedShapePhiInputs(phiInstruction *ir.Instruction, want ...pinnedShapePhiInput) bool {
	if phiInstruction == nil || phiInstruction.Phi == nil || len(phiInstruction.Phi.Inputs) != len(want) {
		return false
	}
	seen := make([]bool, len(want))
	for _, input := range phiInstruction.Phi.Inputs {
		matched := false
		for i, expected := range want {
			if input.Block == expected.block && input.Value == expected.value {
				if seen[i] {
					return false
				}
				seen[i] = true
				matched = true
				break
			}
		}
		if !matched {
			return false
		}
	}
	for _, wasSeen := range seen {
		if !wasSeen {
			return false
		}
	}
	return true
}
