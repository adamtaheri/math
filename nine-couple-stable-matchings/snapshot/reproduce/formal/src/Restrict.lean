import Layer
import Trace
/- The subdomain tests need more than a numerical projection. The actual
selected events must be feasible with the current couples as a new origin.
Here the restricted market is padded by idle ports. -/
namespace MarriageChain.Nine.Local
open Layer Trace Port Classical
noncomputable section

theorem in_kept {H : Layer.Events} {F : Nat → Prop} {n : Nat} {A : Domain 9}
    (mem : A ∈ kept H F n) : ∃ j, j<n ∧ F j ∧ A=H j := by
  induction n with
  | zero => simp [kept] at mem
  | succ n ih =>
    rw [kept] at mem
    split at mem
    · rename_i top
      rcases List.mem_append.mp mem with old | new
      · obtain ⟨j,h,f,e⟩ := ih old
        exact ⟨j,by omega,f,e⟩
      · exact ⟨n,by omega,top,by simpa using new⟩
    · obtain ⟨j,h,f,e⟩ := ih mem
      exact ⟨j,by omega,f,e⟩

theorem seg_plus (H : Sets) (b m n : Nat) :
    Trace.segment H b (m+n) = Trace.segment H b m ++ Trace.segment H (b+m) n := by
  induction m generalizing b with
  | zero => simp [Trace.segment]
  | succ m ih =>
    rw [Nat.succ_add,Trace.segment,Trace.segment,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem sorted {H : Layer.Events} {F : Nat → Prop} {n : Nat} {D : Domain 9} (fit : Fits H F n D) :
    Shuffle (Trace.segment H 0 n) (kept H (fun i => ¬F i) n ++ kept H F n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have old := (ih (restriction fit)).after [H n]
    rw [seg_plus H 0 n 1, Nat.zero_add]
    rw [kept,kept]
    by_cases e : F n
    · rw [if_pos e,if_neg (not_not.mpr e)]
      simpa [List.append_assoc,Trace.segment] using old
    · rw [if_neg e,if_pos e]
      have h := bubble (H n) (kept H F n) (by
        intro A mem i now earlier
        obtain ⟨j,hj,fj,rfl⟩ := in_kept mem
        exact e ((fit j (by omega) fj i earlier).2 n hj (by omega) now))
      rw [List.append_assoc] at old
      rw [List.append_assoc]
      exact .trans old (h.before _)

theorem weaken {B C : Mat Wire} {L : Plan Wire}
    (incl : ∀ i j, B i j → C i j) (old : straight C L) : straight B L := by
  induction L generalizing B C with
  | nil => trivial
  | cons A L ih =>
    obtain ⟨g,a,h,q,tail⟩ := old
    refine ⟨g,a,fun i hi z => h i hi (incl _ _ z),q,ih ?_ tail⟩
    exact fun _ _ z => ⟨z.1,z.2.imp_right (incl _ _)⟩

theorem fresh_start {B : Mat Wire} {L M : Plan Wire}
    (old : straight B (L ++ M)) : straight empty M := by
  induction L generalizing B with
  | nil => exact weaken (fun _ _ => False.elim) old
  | cons _ _ ih =>
    obtain ⟨_,_,_,_,rest⟩ := old
    exact ih rest

theorem first_part {B : Mat Wire} {L M : Plan Wire}
    (old : straight B (L ++ M)) : straight B L := by
  induction L generalizing B with
  | nil => trivial
  | cons _ _ ih =>
    obtain ⟨g,a,h,q,rest⟩ := old
    exact ⟨g,a,h,q,ih rest⟩

theorem segment_shift (H : Layer.Events) (t k n : Nat) :
    Trace.segment (fun i => H (t+i)) k n = Trace.segment H (t+k) n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [Trace.segment,Trace.segment,ih,Nat.add_assoc]

theorem select {H : Layer.Events} {t l : Nat} (sep : Separate H t l) (P : Nat → Prop) :
    ∃ tail, Shuffle (Trace.segment H t l) (kept (fun i => H (t+i)) P l ++ tail) := by
  let R := fun i => H (t+i)
  have fit : Fits R (fun i => ¬ P i) l (fun _ => True) := by
    intro i _ _ a before
    exact ⟨trivial,fun j better hj after =>
      (sep (t+i) (by omega) (t+j) (by omega) (by omega) a before after).elim⟩
  have h := sorted fit
  have eq : (fun i => ¬¬P i) = P := by funext i; simp
  rw [eq] at h
  refine ⟨kept R (fun i => ¬P i) l,?_⟩
  simpa only [R,segment_shift,Nat.add_zero] using h

theorem immediate {W : Walk} {b t l : Nat} {F : Nat → Prop} {D : Domain 9}
    (legal : Legal W b) (time : t+l ≤ W.len) (fit : Fits (moves W) F t D)
    (sep : Separate (moves W) t l) (P : Nat → Prop) :
    straight empty (kept (moves W) F t ++ kept (fun i => moves W (t+i)) P l) := by
  obtain ⟨tail,perm⟩ := select sep P
  have ok := straight_suffix legal 0 (t+l) (by omega)
  rw [initial legal, seg_plus _ 0 t l, Nat.zero_add] at ok
  have q := ((sorted fit).after (Trace.segment (moves W) t l)).trans
    (perm.before _)
  have r := q.straighten (fun _ => id) ok
  rw [List.append_assoc] at r
  have y := fresh_start r
  rw [← List.append_assoc] at y
  exact first_part y

theorem local_table {W : Walk} {b t : Nat} (legal : Legal W b)
    (time : t ≤ W.len) (D : Domain 9) (size : Domain 9 → Nat) :
    let K := kept (moves W) (largest (moves W) t D) t
    straight empty K ∧ (∀ A ∈ K, includes D A) ∧
    h (moves W) t D = run K (fun _ => True) ∧
    ∀ E, includes D E → h (moves W) t E = run K E ∧
      Layer.cost (moves W) (size ∘ moves W) t E = runCost size K E := by
  have fit := largest_fits (moves W) t D
  refine ⟨?_,?_,simultaneous size _ _ _⟩
  · have x := straight_suffix legal 0 t (by omega)
    rw [initial legal] at x
    exact fresh_start ((sorted fit).straighten (fun _ => id) x)
  · intro A mem i hi
    obtain ⟨k,hk,hit,rfl⟩ := in_kept mem
    exact (fit k hk hit i hi).1

#print axioms sorted
#print axioms immediate
#print axioms local_table
end
end MarriageChain.Nine.Local
