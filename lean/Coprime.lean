import Attain
namespace AMIG.Graph

theorem coprimeCriterion (n d t : Nat) (hd : 1≤d) (ht : 1≤t) (cp : d.Coprime t)
    (th : threshold (d+1) (d+1) (2*t) ≤ n) (space : Paired.space d ≤ n-d) :
    IsMinimum n n (d+1) (d+1) (2*t) (2*t*(n-d)) ↔ 2*d ∣ n-d := by
  refine ⟨?_,balancedAttain n d t hd ht th space⟩
  intro h
  obtain ⟨G,H,f,x,y,dom,w⟩ := h.2
  have u := balancedLower G H (List.range n) (List.range n) f (2*t) d hd
    (by omega) rfl (by simpa using th) List.nodup_range List.nodup_range x y dom
  rw [List.length_range,w] at u
  have z : correction d n (2*t)=0 := by omega
  unfold correction at z
  split at z
  next good =>
    have q := good.2
    rw [Nat.mul_div_cancel_left _ (by decide : 0<2)] at q
    simpa [period,cp.gcd_eq_one] using q
  next => contradiction

#print axioms coprimeCriterion
end AMIG.Graph
