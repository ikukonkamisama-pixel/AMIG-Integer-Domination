import Arms
import Groups
namespace AMIG.Graph
set_option maxHeartbeats 2000000

def roomSize (h p : Nat) := 32*h^3*(p+h)^2

theorem feed {G : Simple} {L h p a b : Nat} (g : Grouped G L h p)
    (pos : 0<a) (ab : b ≤ p*a) (size : h*(a+b) ≤ L) (hh : 0<h) :
    Supply G L h a b := by
  constructor
  · exact fun i hi c hc => ab.trans (Nat.mul_le_mul_right a (g.2.2.2 i hi c hc))
  · intro c hc
    have u := (Nat.le_div_iff_mul_le hh).mpr (by rw [Nat.mul_comm]; exact size : (a+b)*h ≤ L)
    exact (u.trans (g.2.1 c hc).1).trans (Nat.le_mul_of_pos_right _ pos)

def cutOff (r k : Nat) := (r-1) + roomSize (r-2) 1 + roomSize (r-1) (k-1) + (r-1)*k

def Realizes (n m r s k w : Nat) :=
  ∃ G H : Simple, ∃ f : Mat,
    free G r s (List.range n) (List.range n) ∧
    free H r s (List.range m) (List.range m) ∧
    Dom G H (List.range n) (List.range m) f k ∧
    mass (List.range n) (List.range m) f ≤ w

theorem bridge (n m r s k : Nat) (hr : 3≤r) (hs : r≤s) (hk : 2≤k)
    (cap : (r-2)*(1+(r-2)) < s) (nm : n≤m) (big : cutOff r k ≤ n) :
    Realizes n m r s k (k*(n-(r-1))+(m-n)+1) := by
  let d := r-1
  let h := r-2
  let L := n-d
  let M := m-h
  have dd : d=r-1 := rfl
  have hh : h=r-2 := rfl
  have l : L=n-d := rfl
  have z : M=m-h := rfl
  unfold cutOff at big
  have room : roomSize h 1 + roomSize d (k-1) + d*k ≤ L := by
    rw [hh,dd]; omega
  have a : L+d=n := by omega
  have b : M+h=m := by omega
  obtain ⟨G,g⟩ := groupedExistence L h 1 (by omega) (by omega)
    (show roomSize h 1 ≤ L by omega)
  obtain ⟨H,t⟩ := groupedExistence M d (k-1) (by omega) (by omega)
    (show roomSize d (k-1) ≤ M by omega)
  have x := coneFree G L d r s (by omega) hs g.1
    (Or.inr (fun i hi => Nat.lt_of_le_of_lt (g.2.2.1 i hi) cap))
  have y := coneFree H M h r s (by omega) hs t.1 (Or.inl (by omega))
  have u : Supply G L h (k-1) 1 := feed g (by omega) (by omega) (by
    have e := Nat.mul_le_mul_right k (show h≤d by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤k)]; omega) (by omega)
  have v : Supply H M d 1 (k-1) := feed t (by omega) (by omega) (by
    rw [Nat.add_sub_of_le (by omega : 1≤k)]; omega) (by omega)
  have dom := boardDom G H L M d h (k-1) 1 (by omega) (by omega) u v
  have cost := boardCost L M d h (k-1) 1
  rw [a] at x
  rw [b] at y
  rw [a,b,Nat.sub_add_cancel (by omega : 1≤k)] at dom
  rw [a,b,Nat.mul_one,Nat.mul_sub,Nat.mul_one,Nat.mul_comm L k] at cost
  refine ⟨_,_,_,x,y,dom,?_⟩
  change _ ≤ k*L+(m-n)+1
  have w := Nat.le_mul_of_pos_left L (by omega : 0<k)
  omega

theorem beginsUpper (r s k : Nat) (hr : 3≤r) (hs : r≤s) (hk : 2≤k)
    (cap : (r-2)*(1+(r-2)) < s) : Begins r s k (cutOff r k) := by
  intro n hn
  simpa [Realizes,Nat.add_assoc] using bridge n (n+2) r s k hr hs hk cap (by omega) hn

#print axioms bridge
#print axioms beginsUpper
end AMIG.Graph
