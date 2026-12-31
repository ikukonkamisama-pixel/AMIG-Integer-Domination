import Bound
namespace AMIG.Graph

def GroupStart (h p N : Nat) : Prop :=
  0 < N ∧ ∀ L, N ≤ L → ∃ G : Simple, Grouped G L h p

theorem leastGroupStart (h p : Nat) (hh : 0<h) (hp : 0<p) :
    ∃ N, GroupStart h p N ∧ (∀ M, GroupStart h p M → N ≤ M) ∧
      1+h*p*(h*p-1) ≤ N ∧ N ≤ 32*h^3*(p+h)^2 := by
  classical
  have a : GroupStart h p (32*h^3*(p+h)^2) :=
    ⟨by positivity, fun L t => groupedExistence L h p hh hp t⟩
  have ex : ∃ N, GroupStart h p N := ⟨_,a⟩
  have b := Nat.find_spec ex
  obtain ⟨G,ban,_,_,low⟩ := b.2 _ (Nat.le_refl _)
  exact ⟨_,b,fun _ t => Nat.find_min' ex t,
    groupedNecessary G _ h p b.1 hh hp ban low,Nat.find_min' ex a⟩

#print axioms leastGroupStart
end AMIG.Graph
