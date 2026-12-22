import model.Base
import model.Quota

namespace ExternalRich.Properties

theorem burst_allowance_value : ExternalRich.Base.burstAllowance =
    GoTT.Runtime.GoInt64.ofInt 5 :=
  ExternalRich.Base.burstAllowance_eq

theorem zero_request_denied (tier : GoTT.Runtime.GoString)
    (q : ExternalRich.Quota.Quota) :
    ExternalRich.Quota.allows tier q (GoTT.Runtime.GoInt64.ofInt 0) = false :=
  ExternalRich.Quota.allows_rejects_zero_request tier q

theorem scale_allows_when_positive (tier : GoTT.Runtime.GoString)
    (q : ExternalRich.Quota.Quota) (request : GoTT.Runtime.GoInt64)
    (hrequest : GoTT.Runtime.GoInt64.le request (GoTT.Runtime.GoInt64.ofInt 0) = false)
    (hlimit : GoTT.Runtime.GoInt64.le q.limit (GoTT.Runtime.GoInt64.ofInt 0) = false)
    (hscale : GoTT.Runtime.GoString.eq tier [115, 99, 97, 108, 101] = true) :
    ExternalRich.Quota.allows tier q request = true := by
  simp [ExternalRich.Quota.allows, hrequest, hlimit, hscale]

theorem team_allows_within_headroom (tier : GoTT.Runtime.GoString)
    (q : ExternalRich.Quota.Quota) (request : GoTT.Runtime.GoInt64)
    (hrequest : GoTT.Runtime.GoInt64.le request (GoTT.Runtime.GoInt64.ofInt 0) = false)
    (hlimit : GoTT.Runtime.GoInt64.le q.limit (GoTT.Runtime.GoInt64.ofInt 0) = false)
    (hscale : GoTT.Runtime.GoString.eq tier [115, 99, 97, 108, 101] = false)
    (hhead : GoTT.Runtime.GoInt64.lt (ExternalRich.Quota.headroom q)
      (GoTT.Runtime.GoInt64.ofInt 0) = false)
    (hteam : GoTT.Runtime.GoString.eq tier [116, 101, 97, 109] = true)
    (hburst : q.burst = false)
    (hfit : GoTT.Runtime.GoInt64.le request (ExternalRich.Quota.headroom q) = true) :
    ExternalRich.Quota.allows tier q request = true := by
  simp [ExternalRich.Quota.allows, hrequest, hlimit, hscale, hhead, hteam, hburst, hfit]

theorem free_allows_single_request (tier : GoTT.Runtime.GoString)
    (q : ExternalRich.Quota.Quota) (request : GoTT.Runtime.GoInt64)
    (hrequest : GoTT.Runtime.GoInt64.le request (GoTT.Runtime.GoInt64.ofInt 0) = false)
    (hlimit : GoTT.Runtime.GoInt64.le q.limit (GoTT.Runtime.GoInt64.ofInt 0) = false)
    (hscale : GoTT.Runtime.GoString.eq tier [115, 99, 97, 108, 101] = false)
    (hhead : GoTT.Runtime.GoInt64.lt (ExternalRich.Quota.headroom q)
      (GoTT.Runtime.GoInt64.ofInt 0) = false)
    (hteam : GoTT.Runtime.GoString.eq tier [116, 101, 97, 109] = false)
    (hfree : GoTT.Runtime.GoString.eq tier [102, 114, 101, 101] = true)
    (hreq1 : GoTT.Runtime.GoInt64.eq request (GoTT.Runtime.GoInt64.ofInt 1) = true)
    (hpositive : GoTT.Runtime.GoInt64.gt (ExternalRich.Quota.headroom q)
      (GoTT.Runtime.GoInt64.ofInt 0) = true) :
    ExternalRich.Quota.allows tier q request = true := by
  simp [ExternalRich.Quota.allows, hrequest, hlimit, hscale, hhead, hteam, hfree,
    hreq1, hpositive]

end ExternalRich.Properties
