import Blocks
import Panels
import SharpLower
namespace AMIG.Graph
set_option maxHeartbeats 1800000

theorem blockAttain (n d t : Nat) (hd : 1≤d) (ht : 1≤t)
    (th : threshold (d+1) (d+1) (2*t) ≤ n)
    (space : Paired.space d ≤ n-d) (dv : 2*(d/d.gcd t) ∣ n-d) :
    IsMinimum n n (d+1) (d+1) (2*t) (2*t*(n-d)) := by
  have sc : 16*(16*(d+1))*(2*t) ≤ n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) th)
  have v := Nat.mul_le_mul_left (16*(16*(d+1))) (show 1≤2*t by omega)
  have e : n-d+d=n := Nat.sub_add_cancel (by omega)
  have low (G H : Simple) (f : Mat) (gx : free G (d+1) (d+1) (List.range n) (List.range n))
      (hy : free H (d+1) (d+1) (List.range n) (List.range n))
      (dom : Dom G H (List.range n) (List.range n) f (2*t)) :
      2*t*(n-d) ≤ mass (List.range n) (List.range n) f := by
    have u := balancedLower G H (List.range n) (List.range n) f (2*t) d hd
      (by omega) rfl (by simpa using th) List.nodup_range List.nodup_range gx hy dom
    rw [List.length_range] at u
    omega
  let g := d.gcd t
  let h := d/g
  let u := t/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left t hd
  have dh : h*g=d := Nat.div_mul_cancel (Nat.gcd_dvd_left d t)
  have tu : g*u=t := Nat.mul_div_cancel' (Nat.gcd_dvd_right d t)
  have hp : 0<h := by
    apply Nat.pos_of_ne_zero; intro z; rw [z,Nat.zero_mul] at dh; omega
  have sz : Paired.space (h*g) ≤ n-d := by rw [dh]; exact space
  obtain ⟨G,ban,degB,sup⟩ := Paired.blockSupply h g (n-d) hp gp dv sz
  have freeG := coneFree G (n-d) d (d+1) (d+1) (by omega) le_rfl ban
    (Or.inr (fun i hi => by have z := degB i hi; omega))
  have dom := Paired.blockDom G (n-d) h g u hp gp (by omega) sup
  have cost : mass (List.range (n-d+h*g)) (List.range (n-d+h*g))
      (Paired.blocks (n-d) h g u) ≤ (n-d)*(g*u)+(n-d)*(g*u) := by
    have a := Paired.panelCost (n-d) h g u
    have b := a
    rw [turn] at b
    unfold mass Paired.blocks
    simp only [add]
    exact Nat.add_le_add a b
  rw [dh,e,tu] at dom cost
  rw [e] at freeG
  rw [← two_mul,← Nat.mul_assoc,Nat.mul_comm 2 (n-d),Nat.mul_assoc,Nat.mul_comm (n-d)] at cost
  exact ⟨low,_,_,_,freeG,freeG,dom,Nat.le_antisymm cost (low _ _ _ freeG freeG dom)⟩

theorem oddGcdCriterion (n d t : Nat) (hd : 1≤d) (ht : 1≤t)
    (th : threshold (d+1) (d+1) (2*t) ≤ n) (space : Paired.space d ≤ n-d)
    (odd : d.gcd t % 2 = 1) :
    IsMinimum n n (d+1) (d+1) (2*t) (2*t*(n-d)) ↔ 2*(d/d.gcd t) ∣ n-d := by
  refine ⟨?_,blockAttain n d t hd ht th space⟩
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
    have a : Nat.gcd 2 (d.gcd t)=1 := by rw [Nat.gcd_rec,odd]; decide
    rw [Nat.mul_div_cancel_left _ (by decide : 0<2),splitPeriod d t hd,a,Nat.div_one,Nat.mul_comm] at q
    exact q
  next => contradiction
#print axioms blockAttain
#print axioms oddGcdCriterion
end AMIG.Graph
