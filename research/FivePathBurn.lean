import FourPathBurn

/-! Delay three, five paths. The finite base is in FivePathCheck.py.
The induction and the interval lemma are independent of the graph reduction. -/
namespace FivePathBurn
open FourPathBurn

/-- An arbitrary number of sites on each side, inside the same interval. -/
def Interior (m : Nat) (x : List Nat) : Prop :=
  ∀ i j : Nat, m ≤ i → m ≤ j → i + j + 1 = x.sum →
    ∃ (u : List Nat) (d : Nat) (v : List Nat),
      x.Perm (u ++ d :: v) ∧ u.sum + m ≤ i ∧ v.sum + m ≤ j

theorem extend_interior {x : List Nat} {d m : Nat} (h : Interior m x)
    (big : d + 2*m ≤ x.sum) : Interior m (d :: x) := by
  intro i j hi hj he
  rw [List.sum_cons] at he
  by_cases q : d + m ≤ i
  · obtain ⟨a,b,c,p,u,v⟩ := h (i-d) j (by omega) hj (by omega)
    exact ⟨d::a,b,c,p.cons d, by rw [List.sum_cons]; omega, v⟩
  · obtain ⟨a,b,c,p,u,v⟩ := h i (j-d) hi (by omega) (by omega)
    refine ⟨a,b,d::c,?_,u,by rw [List.sum_cons]; omega⟩
    have eq : x.Perm ((a ++ [b]) ++ c) := by simpa using p
    simpa using List.perm_cons_append_cons d eq

/-- Distribute successive slots to one of five bins, up to permutation. -/
inductive Allocated : List Nat → List Nat → Prop
  | empty {xs : List Nat} (p : xs.Perm [0,0,0,0,0]) : Allocated [] xs
  | step {d a : Nat} {xs ys : List Nat} (old : Allocated xs (a :: ys))
      {zs : List Nat} (p : zs.Perm ((d+a) :: ys)) : Allocated (d :: xs) zs

def patterns : List (List Nat) :=
  [[3,3,3,4],[3,3,4,4],[3,4,4,4],[4,4,4,4],
   [4,4,4,6],[4,4,4,8],[4,4,4,13],[4,4,6,6]]

def Exceptional (xs : List Nat) : Prop :=
  ∃ s ∈ patterns, ∃ k, xs.Perm (k :: s)

theorem pattern_bounds : ∀ s ∈ patterns, s.sum ≤ 25 ∧ ∀ v ∈ s, v ≤ 13 := by
  decide

def Profiles (t : Nat) : Prop :=
  ∀ xs : List Nat, xs.length = 5 → xs.sum = (seats t).sum →
    (∀ x ∈ xs, 3 ≤ x) → Allocated (seats t) xs ∨ Exceptional xs

theorem room {t : Nat} (ht : 16 ≤ t) :
    5 * ((2 * (t/3) + 1) + 8) < (seats (t+1)).sum := by
  induction ht with
  | refl => decide
  | @step t ht ih =>
    have lower : 16 ≤ t := ht
    rw [seats, List.sum_cons]
    omega

theorem extend {t : Nat} (ht : 16 ≤ t) (base : Profiles 16) : Profiles t := by
  induction ht with
  | refl => exact base
  | @step t ht ih =>
    intro xs len total low
    have ne : xs ≠ [] := by intro e; simp [e] at len
    let a := xs.max ne
    let d := 2*(t/3)+1
    let ys := xs.erase a
    have pa : xs.Perm (a :: ys) := List.perm_cons_erase (List.max_mem ne)
    have sum : xs.sum = a + ys.sum := by simpa using pa.sum_nat
    have large : xs.sum ≤ a * 5 := by
      simpa [len,a] using List.sum_le_max_mul_length_nat ne
    have bound := room ht
    have more : 5 * (d + 8) < xs.sum := by rw [total]; exact bound
    rw [seats,List.sum_cons] at total
    have aa : d + 9 ≤ a := by omega
    have rel : ((a-d)::ys).sum = (seats t).sum := by
      rw [List.sum_cons]; unfold d at *; omega
    have len' : ((a-d)::ys).length = 5 := by
      simpa using pa.length_eq.symm.trans len
    have low' : ∀ x ∈ ((a-d)::ys), 3 ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact low _ (pa.mem_iff.mpr (List.mem_cons_of_mem _ hx))
    rcases ih _ len' rel low' with done | ⟨s,hs,k,perm⟩
    · left
      rw [seats]
      have eq : d + (a-d) = a := by omega
      exact Allocated.step (d := d) done (by rw [eq]; exact pa)
    · right
      have ⟨size,small⟩ := pattern_bounds s hs
      have sm := perm.sum_nat
      simp only [List.sum_cons] at sm
      have hk : k ∈ (a-d)::ys := perm.mem_iff.mpr (by simp)
      rcases List.mem_cons.mp hk with e | e
      · subst k
        exact ⟨s,hs,a,pa.trans ((perm.cons_inv).cons a)⟩
      · have ka : k ≤ a := List.le_max_of_mem
          (pa.mem_iff.mpr (List.mem_cons_of_mem _ e))
        have mem : a-d ∈ k::s := perm.mem_iff.mp (by simp)
        rcases List.mem_cons.mp mem with eq | mem
        · subst k
          exact ⟨s,hs,a,pa.trans ((perm.cons_inv).cons a)⟩
        · have := small _ mem
          omega

#print axioms extend
#print axioms extend_interior
end FivePathBurn
