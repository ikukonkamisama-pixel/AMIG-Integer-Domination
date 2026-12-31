import Uniform
namespace AMIG.Graph
set_option maxHeartbeats 2000000

def allBound (r s : Nat) := constUpper r s + roomSize (r-1) 2

theorem equalWide (n r s k : Nat) (hr : 3≤r) (hs : r≤s)
    (wide : (r-1)*(2+(r-1)) < s) (hk : 2≤k)
    (big : allBound r s*k^2 ≤ n) :
    IsMinimum n n r s k (k*(n-(r-1))) := by
  let d := r-1
  let L := n-d
  have dd : d=r-1 := rfl
  have ll : L=n-d := rfl
  unfold allBound at big
  rw [Nat.add_mul] at big
  have sz := sizeControl r s k hr hk
  have th : threshold r s k ≤ n := by omega
  have low (G H : Simple) (f : Mat)
      (gx : free G r s (List.range n) (List.range n))
      (hy : free H r s (List.range n) (List.range n))
      (dom : Dom G H (List.range n) (List.range n) f k) :
      k*(n-(r-1)) ≤ mass (List.range n) (List.range n) f := by
    have v := lower G H (List.range n) (List.range n) f k r s (by omega) hk
      (Nat.le_refl _) (by simpa using th) gx hy dom
    simp only [List.length_range,Nat.sub_self,Nat.add_zero] at v
    have z := Nat.mul_le_mul_left k (Nat.sub_le n (r-1))
    omega
  have u := Nat.le_mul_of_pos_right (roomSize d 2) (by positivity : 0<k^2)
  have sc : cutOff r k ≤ constUpper r s*k^2 := le_of_max_le_left sz
  unfold cutOff at sc
  rw [← dd] at sc
  rw [← dd] at big
  have e : L+d=n := by omega
  obtain ⟨G,g⟩ := groupedExistence L d 2 (by omega) (by omega)
    (show roomSize d 2 ≤ L by omega)
  have ban := coneFree G L d r s (by omega) hs g.1
    (Or.inr (fun i hi => Nat.lt_of_le_of_lt (g.2.2.1 i hi) wide))
  let a := k/2
  let b := k-a
  have ab : a+b=k := by unfold b a; omega
  have ba : b+a=k := by omega
  have p : Supply G L d a b := feed g (by unfold a; omega) (by unfold b a; omega)
    (by rw [ab]; omega) (by omega)
  have q : Supply G L d b a := feed g (by unfold b a; omega) (by unfold b a; omega)
    (by rw [ba]; omega) (by omega)
  have dom := boardDom G G L L d d a b (by omega) (by omega) p q
  have w := boardCost L L d d a b
  rw [e] at ban
  rw [e,ab] at dom
  rw [e,← Nat.mul_add,ab,Nat.mul_comm] at w
  exact ⟨low,_,_,_,ban,ban,dom,Nat.le_antisymm w (low _ _ _ ban ban dom)⟩

def AllStart (r s k N : Nat) :=
  RectStart r s k N ∧ ∀ n, N≤n → IsMinimum n n r s k (k*(n-(r-1)))

theorem leastAll (r s k : Nat) (hr : 3≤r) (hs : r≤s)
    (wide : (r-1)*(2+(r-1)) < s) (hk : max (startK r s) (s+2) ≤ k) :
    ∃ N, AllStart r s k N ∧ (∀ M, AllStart r s k M → N≤M) ∧
      k^2 ≤ 512*r*(s-1)*N ∧ N ≤ allBound r s*k^2 := by
  classical
  have cap : (r-2)*(1+(r-2)) < s := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (by omega : r-2 ≤ r-1) (by omega : 1+(r-2) ≤ 2+(r-1))) wide
  obtain ⟨T,t,minT,lo,hi⟩ := leastRect r s k hr hs cap hk
  have up : AllStart r s k (allBound r s*k^2) := by
    refine ⟨?_,fun n hn => equalWide n r s k hr hs wide (by omega) hn⟩
    intro n hn
    unfold allBound at hn
    rw [Nat.add_mul] at hn
    exact t n (by omega)
  have ex : ∃ N, AllStart r s k N := ⟨_,up⟩
  exact ⟨_,Nat.find_spec ex,fun _ v => Nat.find_min' ex v,
    lo.trans (Nat.mul_le_mul_left _ (minT _ (Nat.find_spec ex).1)),Nat.find_min' ex up⟩

#print axioms equalWide
#print axioms leastAll
end AMIG.Graph
