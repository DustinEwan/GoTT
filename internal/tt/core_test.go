package tt

import "testing"

func TestTypeInspectionAndEquality(t *testing.T) {
	boolType := BoolType()
	unitType := UnitType()
	if boolType.Kind() != BoolKind || boolType.String() != "Bool" {
		t.Fatalf("BoolType inspection = (%v, %q)", boolType.Kind(), boolType.String())
	}
	if unitType.Kind() != UnitKind || unitType.String() != "Unit" {
		t.Fatalf("UnitType inspection = (%v, %q)", unitType.Kind(), unitType.String())
	}
	if !boolType.Equal(BoolType()) || boolType.Equal(unitType) || boolType.Equal(nil) {
		t.Fatal("basic type equality is incorrect")
	}
	if from, to := boolType.ArrowParts(); from != nil || to != nil {
		t.Fatalf("non-arrow ArrowParts = (%v, %v), want nil, nil", from, to)
	}

	nested := Arrow(unitType, Arrow(boolType, unitType))
	if nested.Kind() != ArrowKind || nested.String() != "Unit -> Bool -> Unit" {
		t.Fatalf("arrow inspection = (%v, %q)", nested.Kind(), nested.String())
	}
	from, to := nested.ArrowParts()
	if !from.Equal(UnitType()) || !to.Equal(Arrow(BoolType(), UnitType())) {
		t.Fatalf("arrow parts = (%v, %v)", from, to)
	}
	if !nested.Equal(Arrow(UnitType(), Arrow(BoolType(), UnitType()))) {
		t.Fatal("structurally equal arrow types are not Equal")
	}
	if nested.Equal(Arrow(BoolType(), UnitType())) || nested.Equal(boolType) || nested.Equal(nil) {
		t.Fatal("unequal types compared equal")
	}
}

func TestIntTypeInspection(t *testing.T) {
	intType := IntType()
	if intType.Kind() != IntKind || intType.String() != "Int" {
		t.Fatalf("IntType inspection = (%v, %q)", intType.Kind(), intType.String())
	}
	if !intType.Equal(IntType()) || intType.Equal(BoolType()) || intType.Equal(UnitType()) || intType.Equal(nil) {
		t.Fatal("Int type equality is incorrect")
	}
	if from, to := intType.ArrowParts(); from != nil || to != nil {
		t.Fatalf("Int ArrowParts = (%v, %v), want nil, nil", from, to)
	}
}
