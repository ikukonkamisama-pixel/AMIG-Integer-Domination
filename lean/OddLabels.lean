import Paired
import Prime
namespace AMIG.Graph.Paired
set_option maxHeartbeats 2500000

theorem coloredMate (b : Nat → Nat) (d L : Nat) (hd : 0<d) (dv : 2*d ∣ L)
    (sm : ∀ i, i<d → b i<L) (res : ∀ i, i<d → b i%(2*d)=2*i+1)
    (x c : Nat) (hx : x<L) (hc : c<d) :
    1 ≤ deg (sumGraph b d L) (group L d c) x := by
  let i := (x/2+c)%d
  have hi : i<d := Nat.mod_lt _ hd
  let y := mate L x (b i)
  have hy : y<L := Nat.mod_lt _ (by omega)
  have e : (x+y)%L=b i := mateEq L x _ hx (sm i hi)
  have q : (x+y)%(2*d)=2*i+1 := by
    rw [← Nat.mod_mod_of_dvd (x+y) dv,e,res i hi]
  let z := 2*c+1-x%2
  have zs : z<2*d := by unfold z; omega
  have u : (x+z)%(2*d)=2*i+1 := by
    rw [show x+z=2*(x/2+c)+1 by unfold z; omega]
    rw [← Nat.mod_add_mod,Nat.mul_mod_mul_left]
    exact Nat.mod_eq_of_lt (by change 2*i+1<2*d; omega)
  have zz : y%(2*d)=z := by
    apply cancelMod (Nat.mod_lt _ (by omega : 0<2*d)) zs (Nat.mod_lt x (by omega : 0<2*d))
    rw [Nat.add_comm,Nat.add_comm z,← Nat.add_mod,Nat.mod_add_mod,q,u]
  have color : y/2%d=c := by
    rw [← Nat.mod_mul_right_div_self,zz]
    unfold z; omega
  have ne : x≠y := by
    intro t
    rw [t,show y+y=2*y by omega,Nat.mul_mod_mul_left] at q
    omega
  apply List.length_filter_pos_iff.mpr
  exact ⟨y,inGroup.mpr ⟨hy,color⟩,edgeSum.mpr ⟨ne,i,hi,e⟩⟩

def space (d : Nat) := 8*(2*d)*((4*d)*(4*d))

theorem make (d L t : Nat) (hd : 0<d) (dv : 2*d ∣ L) (large : space d ≤ L) :
    ∃ G : Simple, free G 2 2 (List.range L) (List.range L) ∧
      (∀ i, i<L → deg G (List.range L) i ≤ d) ∧ Supply G L d t t := by
  obtain ⟨P,pr,lo,up⟩ := Nat.exists_prime_lt_and_le_two_mul (2*d) (by omega)
  have hp : 2<P := by omega
  have sz : 8*(2*d)*(P*P) ≤ L :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : P≤4*d) (by omega : P≤4*d))).trans large
  let b := fun i => label P (2*d) (2*i+1)
  have sid : Sidon b d L := by
    intro i j k l hi hj hk hl e
    have v := labelSidon P (2*d) (2*d) L pr hp (by omega) lo sz
      (2*i+1) (2*j+1) (2*k+1) (2*l+1) (by omega) (by omega) (by omega) (by omega) e
    omega
  have sm (i : Nat) (hi : i<d) : b i<L := by
    have v := labelBound P (2*d) (2*i+1) hp (by omega) (by omega)
    unfold b
    rw [Nat.mul_assoc] at sz v
    omega
  have res (i : Nat) (hi : i<d) : b i%(2*d)=2*i+1 := by
    unfold b label
    rw [show 2*(2*d)*baseCode P (2*i+1)=2*d*(2*baseCode P (2*i+1)) by ring,
      Nat.mul_add_mod,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : 2*i+1<2*d)]
  refine ⟨sumGraph b d L,sumFree _ _ _ _ le_rfl sid,degreeMax _ _ _ _ le_rfl sm,?_,?_⟩
  · intro i hi c hc
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right t (coloredMate b d L hd dv sm res i c hi hc)
  · intro c hc
    have big : 2*d ≤ L := by
      have u := Nat.mul_le_mul_left (8*(2*d)) (show 1≤P*P from Nat.mul_pos pr.pos pr.pos)
      omega
    have q : [2*c,2*c+1].length ≤ (group L d c).length := by
      apply subsetLen (by simp)
      intro x hx
      apply inGroup.mpr
      simp at hx
      exact ⟨by omega, by rw [show x/2=c by omega,Nat.mod_eq_of_lt hc]⟩
    simpa only [List.length_cons,List.length_nil,Nat.succ_eq_add_one,Nat.reduceAdd,two_mul] using Nat.mul_le_mul_right t q

#print axioms make
end AMIG.Graph.Paired
