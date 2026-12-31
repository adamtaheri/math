import Links
namespace Plane267
open Graph

/-- Tag the entries of each row by its vertex. -/
def cells {α : Type} (f : Nat → List α) : List (Nat × α) :=
  (List.range 267).flatMap fun u => (f u).map (Prod.mk u)

theorem cells_mem {α : Type} (f : Nat → List α) (u : Nat) (x : α) :
    (u,x) ∈ cells f ↔ u < 267 ∧ x ∈ f u := by
  simp [cells]

theorem cells_nodup {α : Type} (f : Nat → List α) (hs : ∀ u, u < 267 → (f u).Nodup) :
    (cells f).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u hu
    exact List.Pairwise.map (Prod.mk u)
      (fun x y h h' => h (congrArg Prod.snd h')) (hs u (List.mem_range.mp hu))
  · apply List.Pairwise.imp _ (List.nodup_range (n := 267))
    intro u v huv x hx y hy hxy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact huv (congrArg Prod.fst hxy)

def edges (r : Nat → List Nat) : List (Nat × Nat) :=
  cells fun u => (r u).filter fun v => decide (u < v)

/-- The first vertex of an oriented face is its least vertex. -/
def faces (r : Nat → List Nat) : List (Nat × Nat × Nat) :=
  cells fun u => (pairs (r u)).filter fun p => decide (u < p.1 ∧ u < p.2)

def isCorner (r : Nat → List Nat) (u v w : Nat) : Prop :=
  (v,w) ∈ pairs (r u)

def onFace (r : Nat → List Nat) (u v w : Nat) : Prop :=
  (u,v,w) ∈ faces r ∨ (v,w,u) ∈ faces r ∨ (w,u,v) ∈ faces r

theorem edges_nodup : (edges rot).Nodup :=
  cells_nodup _ fun _ h => (row h).2.1.sublist List.filter_sublist

theorem faces_nodup : (faces rot).Nodup := by
  apply cells_nodup
  intro u hu
  apply List.Nodup.sublist List.filter_sublist
  have hm : ((pairs (rot u)).map Prod.fst).Nodup := by
    rw [pairs_fst]
    exact (row hu).2.1
  exact (List.pairwise_map.mp hm).imp fun h h' => h (congrArg Prod.fst h')

theorem edges_mem (u v : Nat) : (u,v) ∈ edges rot ↔ adj u v = true ∧ u < v := by
  rw [edges, cells_mem,List.mem_filter,adjacency,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨(endpoints h.1).1,h⟩⟩

theorem faces_mem (u v w : Nat) : (u,v,w) ∈ faces rot ↔
    isCorner rot u v w ∧ u < v ∧ u < w := by
  rw [faces,cells_mem,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨(endpoints ((adjacency u v).mp (mem_fst h.1))).1,h⟩⟩

theorem sides {u v w : Nat} (h : isCorner rot u v w) :
    adj u v = true ∧ adj v w = true ∧ adj w u = true :=
  ⟨(adjacency u v).mp (mem_fst h), (adjacency v w).mp (mem_fst (turn h)),
    (adjacency w u).mp (mem_fst (turn (turn h)))⟩

theorem face_order (u v w : Nat) :
    onFace rot u v w ↔ isCorner rot u v w := by
  rw [onFace, faces_mem, faces_mem, faces_mem]
  constructor
  · rintro (h|h|h)
    · exact h.1
    · exact turn (turn h.1)
    · exact turn h.1
  · intro h
    obtain ⟨h1,h2,h3⟩ := sides h
    have h4 := (endpoints h1).2.2
    have h5 := (endpoints h2).2.2
    have h6 := (endpoints h3).2.2
    by_cases huv : u < v
    · by_cases huw : u < w
      · exact Or.inl ⟨h,huv,huw⟩
      · exact Or.inr (Or.inr ⟨turn (turn h),by omega,by omega⟩)
    · by_cases hvw : v < w
      · exact Or.inr (Or.inl ⟨turn h,hvw,by omega⟩)
      · exact Or.inr (Or.inr ⟨turn (turn h),by omega,by omega⟩)

theorem one_face {u v : Nat} (h : adj u v = true) :
    ∃ w, onFace rot u v w ∧ ∀ z, onFace rot u v z → z = w := by
  obtain ⟨w,hw⟩ := successor ((adjacency u v).mpr h)
  exact ⟨w,(face_order _ _ _).mpr hw,
    fun z hz => unique_turn ((face_order _ _ _).mp hz) hw⟩

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
theorem edge_count : (edges rot).length = 795 := by decide +kernel
theorem face_count : (faces rot).length = 530 := by decide +kernel
theorem euler : 267 + (faces rot).length = 2 + (edges rot).length := by
  rw [face_count,edge_count]
end Plane267
