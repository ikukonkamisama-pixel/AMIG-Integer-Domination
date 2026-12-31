import Prime
namespace AMIG.Graph
set_option maxHeartbeats 1500000

theorem balance (L h c : Nat) (hh : 0<h) (hc : c<h) :
    L/h ≤ (group L h c).length ∧ (group L h c).length ≤ L/h + 1 := by
  constructor
  · have e := List.length_range' (s:=c) (n:=L/h) (step:=h)
    conv => lhs; rw [← e]
    apply subsetLen (List.nodup_range' _ hh)
    intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_range'.mp hi
    have u := Nat.mul_le_mul_left h (show t+1≤L/h by omega)
    have z := Nat.mul_div_le L h
    rw [Nat.mul_succ] at u
    exact inGroup.mpr ⟨by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]⟩
  · have e := List.length_range' (s:=c) (n:=L/h+1) (step:=h)
    conv => rhs; rw [← e]
    apply subsetLen (List.nodup_range.sublist List.filter_sublist)
    intro i hi
    obtain ⟨a,b⟩ := inGroup.mp hi
    apply List.mem_range'.mpr
    have v : i/h ≤ L/h := Nat.div_le_div_right (Nat.le_of_lt a)
    exact ⟨i/h,by omega,by rw [← b,Nat.mod_add_div]⟩

def Grouped (G : Simple) (L h p : Nat) : Prop :=
  free G 2 2 (List.range L) (List.range L) ∧
  (∀ c, c<h → L/h ≤ (group L h c).length ∧ (group L h c).length ≤ L/h+1) ∧
  (∀ x, x<L → deg G (List.range L) x ≤ h*(p+h)) ∧
  (∀ x, x<L → ∀ c, c<h → p ≤ deg G (group L h c) x)

theorem groupedExistence (L h p : Nat) (hh : 0<h) (hp : 0<p)
    (room : 32*h^3*(p+h)^2 ≤ L) : ∃ G : Simple, Grouped G L h p := by
  let u := h*(p+h)
  have hu : 2 ≤ u := by
    have v := Nat.mul_le_mul (show 1≤h by omega) (show 2≤p+h by omega)
    unfold u; omega
  obtain ⟨P,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul u (by omega)
  have big : 2<P := by omega
  let M := if L%h=0 then L else L%h + (h - L%h) + h*(L/h)
  have e := Nat.mod_add_div L h
  have v := Nat.mod_lt L hh
  have lm : L ≤ M := by unfold M;split <;> omega
  have ml : M < L+h := by unfold M;split <;> omega
  have dv : h ∣ M := by
    unfold M
    split
    next t => exact Nat.dvd_of_mod_eq_zero t
    next =>
      rw [Nat.add_sub_of_le v.le]
      exact Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_mul_right _ _)
  have space : 8*h*(P*P) ≤ M := by
    have z := Nat.mul_le_mul_left (8*h) (Nat.mul_le_mul hi hi)
    have a : 8*h*(2*u*(2*u))=32*h^3*(p+h)^2 := by unfold u; ring
    exact z.trans ((le_of_eq a).trans (room.trans lm))
  have sm (i : Nat) (t : i<u) : label P h i<M := by
    have z := labelBound P h i big hh (by omega)
    nlinarith
  have rs (i : Nat) : label P h i%h=i%h := by
    unfold label
    rw [show 2*h*baseCode P i=h*(2*baseCode P i) by ring,Nat.mul_add_mod,Nat.mod_mod]
  have sid := labelSidon P h u M prime big hh lo space
  exact ⟨sumGraph (label P h) u M, sumFree _ _ _ _ lm sid, fun c => balance L h c hh,
    degreeMax _ _ _ _ lm sm, fun x hx c hc => groupDegree _ h p M L hh lm ml dv sid sm rs x c hx hc⟩

#print axioms groupedExistence
end AMIG.Graph
