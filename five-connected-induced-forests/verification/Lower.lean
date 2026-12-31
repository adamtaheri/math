import Support
import Disk

namespace Cert
namespace Peeling
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

/- A row (x,p) allows p as the only later neighbor of x. For a vertex
   with no later neighbor we may use p = x. All adjacency checks are
   made against the original graph on 267 vertices. -/
def valid : List (Nat × Nat) → Bool
  | [] => true
  | (x,p)::t =>
    (t.all fun q => !Graph.adj x q.1 || q.1 == p) && valid t

def mask : List (Nat × Nat) → Nat
  | [] => 0
  | (x,_)::t => 2^x ||| mask t

theorem occurs {x : Nat} {L : List (Nat × Nat)}
    (h : (mask L).testBit x = true) : ∃ p, (x,p) ∈ L := by
  induction L with
  | nil => simp [mask] at h
  | cons row t ih =>
    obtain ⟨v,p⟩ := row
    rw [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at h
    rcases h with h|h
    · have e : v = x := of_decide_eq_true h
      exact ⟨p, by simp [e]⟩
    · obtain ⟨r,hr⟩ := ih h
      exact ⟨r,List.mem_cons_of_mem _ hr⟩

theorem sound {L : List (Nat × Nat)} (h : valid L = true) : Forest (mask L) := by
  induction L with
  | nil =>
    rintro A sub ⟨x,hx⟩ _
    have b := (sub x hx).2
    simp [mask] at b
  | cons row t ih =>
    obtain ⟨v,p⟩ := row
    rw [valid,Bool.and_eq_true,List.all_eq_true] at h
    intro A sub ne st
    have later : ∀ x, A x → x ≠ v → Sel (mask t) x := by
      intro x hx d
      obtain ⟨b,f⟩ := sub x hx
      rw [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at f
      exact ⟨b,f.resolve_left (fun e => d (of_decide_eq_true e).symm)⟩
    have unique : ∀ x, A x → Graph.adj v x = true → x = p := by
      intro x hx e
      have d : x ≠ v := by
        intro eq
        rw [eq,Graph.adj_irrefl] at e
        contradiction
      obtain ⟨r,hr⟩ := occurs (later x hx d).2
      simpa [e] using h.1 (x,r) hr
    have absent : ¬ A v := by
      intro hv
      obtain ⟨x,y,hx,hy,d,e,f⟩ := st v hv
      exact d ((unique x hx e).trans (unique y hy f).symm)
    exact ih h.2 A (fun x hx => later x hx (fun e => absent (e ▸ hx))) ne st

def order : List (Nat × Nat) := [
  (3, 9), (7, 17), (17, 16), (16, 15), (15, 14), (14, 9), (23, 24),
  (24, 21), (21, 8), (29, 39), (39, 35), (35, 34), (34, 37), (37, 36),
  (36, 31), (45, 46), (46, 43), (43, 30), (30, 31), (31, 9), (9, 8),
  (8, 0), (47, 53), (51, 61), (61, 60), (60, 59), (59, 58), (58, 53),
  (67, 68), (68, 65), (65, 52), (73, 83), (83, 79), (79, 78), (78, 81),
  (81, 80), (80, 75), (89, 90), (90, 87), (87, 74), (74, 75), (75, 53),
  (53, 52), (52, 0), (93, 111), (101, 105), (105, 106), (106, 103), (103, 99),
  (99, 97), (111, 112), (112, 109), (109, 96), (96, 97), (97, 119), (117, 127),
  (127, 123), (123, 122), (122, 125), (125, 124), (124, 119), (119, 118), (118, 131),
  (131, 134), (133, 134), (134, 134), (137, 155), (145, 149), (149, 150), (150, 147),
  (147, 143), (143, 141), (155, 156), (156, 153), (153, 140), (140, 141), (141, 163),
  (161, 171), (171, 167), (167, 166), (166, 169), (169, 168), (168, 163), (163, 162),
  (162, 175), (175, 178), (177, 178), (178, 178), (187, 190), (189, 192), (190, 194),
  (192, 194), (194, 183), (183, 181), (181, 199), (199, 200), (200, 197), (197, 184),
  (184, 202), (201, 202), (202, 215), (215, 214), (214, 213), (213, 212), (212, 208),
  (221, 222), (222, 218), (218, 208), (208, 206), (206, 0), (0, 250), (231, 234),
  (233, 236), (234, 238), (236, 238), (238, 227), (227, 225), (225, 243), (243, 244),
  (244, 241), (241, 228), (228, 246), (245, 246), (246, 259), (250, 252), (259, 258),
  (258, 257), (257, 256), (256, 252), (252, 262), (262, 266), (265, 266), (266, 266)]

def witness : Nat := mask order

theorem checked : valid order = true := by decide +kernel
theorem size : Disk.weight witness 267 = 133 := by decide +kernel
theorem bounded : witness < 2^267 := by decide +kernel

end Peeling

theorem lower : ∃ S : Nat, S < 2^267 ∧ Forest S ∧ Disk.weight S 267 = 133 :=
  ⟨Peeling.witness, Peeling.bounded, Peeling.sound Peeling.checked, Peeling.size⟩

#print axioms lower
end Cert
