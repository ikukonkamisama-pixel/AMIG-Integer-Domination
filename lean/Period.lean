import General
namespace AMIG.Graph
set_option maxHeartbeats 2000000

theorem reduceDiv (d t n : Nat) (hd : 0<d) :
    d ∣ t*n ↔ d/(Nat.gcd d t) ∣ n := by
  have gp := Nat.gcd_pos_of_pos_left t hd
  have cp := Nat.coprime_div_gcd_div_gcd gp
  have e := Nat.mul_div_cancel' (Nat.gcd_dvd_left d t)
  have f := Nat.mul_div_cancel' (Nat.gcd_dvd_right d t)
  constructor
  · intro a
    apply cp.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gp
    rw [e,← Nat.mul_assoc,f]
    exact a
  · rintro ⟨u,rfl⟩
    refine ⟨t/d.gcd t*u,?_⟩
    calc
      _ = (d.gcd t*(t/d.gcd t))*(d/d.gcd t*u) := by rw [f]
      _ = (d.gcd t*(d/d.gcd t))*(t/d.gcd t*u) := by ac_rfl
      _ = _ := by rw [e]

def period (d t : Nat) := 2*d/(d.gcd t * Nat.gcd 2 (d.gcd t))

theorem splitPeriod (d t : Nat) (hd : 0<d) :
    period d t = d/(d.gcd t) * (2/Nat.gcd 2 (d.gcd t)) := by
  let g := d.gcd t
  have gp := Nat.gcd_pos_of_pos_left t hd
  have u := Nat.gcd_pos_of_pos_left g (by decide : 0<2)
  have e := Nat.mul_div_cancel' (Nat.gcd_dvd_left d t)
  have f := Nat.mul_div_cancel' (Nat.gcd_dvd_left 2 g)
  have q : 2*d = (g * Nat.gcd 2 g) * (d/g * (2/Nat.gcd 2 g)) := by
    calc
      _ = (Nat.gcd 2 g * (2/Nat.gcd 2 g)) * (g*(d/g)) := by rw [f]; unfold g; rw [e]
      _ = _ := by ac_rfl
  unfold period
  rw [q,Nat.mul_div_cancel_left _ (Nat.mul_pos gp u)]

theorem factorRule (g h u m : Nat) (gp : 0<g) (hp : 0<h) (cp : h.Coprime u) :
    Arithmetic (g*h) (g*u) (h*m) ↔ 2 ∣ g*m := by
  have p : g*h*(h*m) = g*m*(h*h) := by ac_rfl
  have q : (g*u)^2*(h*m) = (g*h)*(g*m*(u*u)) := by rw [Nat.pow_two]; ac_rfl
  have r : 2*(g*h) = (g*h)*2 := Nat.mul_comm _ _
  unfold Arithmetic
  rw [p,q,r]
  constructor
  · rintro ⟨_,x,y⟩
    have b := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos gp hp) y
    by_cases a : 2 ∣ g*m
    · exact a
    have odd : g*m%2=1 := by omega
    have even (v : Nat) (w : 2 ∣ g*m*(v*v)) : 2 ∣ v := by
      have z := Nat.mod_eq_zero_of_dvd w
      rw [Nat.mul_mod,odd,Nat.one_mul,Nat.mod_mod,Nat.mul_mod] at z
      by_cases e : v%2=0
      · exact Nat.dvd_of_mod_eq_zero e
      rw [show v%2=1 by omega] at z
      contradiction
    have z := Nat.dvd_gcd (even h x) (even u b)
    rw [cp.gcd_eq_one] at z
    omega
  · intro a
    refine ⟨⟨u*m,by ac_rfl⟩,Nat.dvd_mul_right_of_dvd a _,?_⟩
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_right_of_dvd a _)

theorem periodIff (d t n : Nat) (hd : 0<d) :
    Arithmetic d t n ↔ period d t ∣ n := by
  let g := d.gcd t
  let h := d/g
  let u := t/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left t hd
  have e : g*h=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d t)
  have f : g*u=t := Nat.mul_div_cancel' (Nat.gcd_dvd_right d t)
  have hp : 0<h := by
    by_cases z : h=0
    · rw [z,Nat.mul_zero] at e; omega
    exact Nat.pos_of_ne_zero z
  have cp : h.Coprime u := Nat.coprime_div_gcd_div_gcd gp
  rw [splitPeriod d t hd]
  change Arithmetic d t n ↔ h*(2/Nat.gcd 2 g) ∣ n
  have factor (m : Nat) : Arithmetic d t (h*m) ↔ 2/Nat.gcd 2 g ∣ m := by
    have w := factorRule g h u m gp hp cp
    rw [e,f,reduceDiv 2 g m (by decide)] at w
    exact w
  constructor
  · intro a
    obtain ⟨m,rfl⟩ := (reduceDiv d t n hd).mp a.1
    exact Nat.mul_dvd_mul_left h ((factor m).mp a)
  · rintro ⟨m,rfl⟩
    rw [Nat.mul_assoc]
    exact (factor _).mpr (Nat.dvd_mul_right _ _)
#print axioms periodIff
end AMIG.Graph
