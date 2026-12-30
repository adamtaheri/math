import Alloc
namespace Alloc
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def marg (l : List Nat) : Margin := fun i => l[i.val]?.getD 0
def claim (e : List Edge) (u v : List Nat) (rows : List (List Nat)) : Prop := ∀ a : List Entry, a ∈ rows.map (e.zip ·) ↔ Fits e (marg u) (marg v) a
theorem key76 : claim [(0,0),(0,1),(1,0),(1,1),(1,2)] [3,6,0,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,2,1,3],[2,1,1,2,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key76
theorem key77 : claim [(0,0),(0,1),(1,0),(1,1),(1,2)] [3,6,0,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,3,1,2],[2,1,2,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key77
theorem key78 : claim [(0,0),(0,1),(1,0),(1,1),(1,2)] [3,6,0,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,4,1,1],[2,1,3,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key78
theorem key79 : claim [(0,0),(0,1),(1,0),(1,1)] [3,6,0,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,5,1],[2,1,4,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key79
theorem key82 : claim [(0,0),(0,1),(1,0),(1,1),(1,2)] [3,6,0,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,3,2,1],[2,1,2,3,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key82
theorem key83 : claim [(0,0),(0,1),(1,0),(1,1)] [3,6,0,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,4,2],[2,1,3,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key83
theorem key296 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3)] [4,5,0,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key296
theorem key297 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)] [4,5,0,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,3,1,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key297
theorem key315 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)] [4,5,0,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,1,2,2,2,1],[1,2,1,2,1,2],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key315
theorem key319 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,3)] [4,5,0,0,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,1,2,1,2],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key319
theorem key320 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,3)] [4,5,0,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,3,1,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key320
theorem key321 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [4,5,0,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,4,1],[2,1,1,3,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key321
theorem key323 : claim [(0,0),(0,1),(1,0),(1,1),(1,2)] [4,5,0,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[2,2,2,1,2],[3,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key323
theorem key324 : claim [(0,0),(0,1),(1,0),(1,1),(1,2)] [4,5,0,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,3,1,1],[3,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key324
theorem key325 : claim [(0,0),(0,1),(1,0),(1,1)] [4,5,0,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[2,2,4,1],[3,1,3,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key325
theorem key328 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [4,5,0,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,3,2],[2,1,1,2,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key328
theorem key330 : claim [(0,0),(0,1),(1,0),(1,1),(1,2)] [4,5,0,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,3,1,1],[2,2,2,2,1],[3,1,1,3,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key330
theorem key331 : claim [(0,0),(0,1),(1,0),(1,1)] [4,5,0,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,3,4,1],[2,2,3,2],[3,1,2,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key331
theorem key446 : claim [(0,0),(0,1),(1,2),(1,3),(2,0),(2,1),(2,2)] [3,2,4,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key446
theorem key448 : claim [(0,0),(0,1),(1,0),(1,2),(2,0),(2,1),(2,2)] [3,2,4,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key448
theorem key594 : claim [(0,0),(0,1),(1,3),(2,0),(2,1),(2,2)] [3,2,4,0,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,2,2,1,1],[2,1,2,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key594
theorem key595 : claim [(0,0),(0,1),(1,2),(2,0),(2,1)] [3,2,4,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,3,1],[2,1,2,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key595
theorem key597 : claim [(0,0),(0,1),(1,0),(1,3),(2,0),(2,1),(2,2)] [3,2,4,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key597
theorem key598 : claim [(0,0),(0,1),(1,0),(1,2),(2,0),(2,1)] [3,2,4,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key598
theorem key600 : claim [(0,0),(0,1),(1,0),(2,0),(2,1),(2,2)] [3,2,4,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,2,2,1,1],[2,1,2,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key600
theorem key601 : claim [(0,0),(0,1),(1,0),(2,0),(2,1)] [3,2,4,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,2,3,1],[2,1,2,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key601
theorem key609 : claim [(0,0),(0,1),(1,1),(1,2),(2,0),(2,1)] [3,2,4,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key609
theorem key611 : claim [(0,0),(0,1),(1,0),(2,0),(2,1)] [3,2,4,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,2,2,2],[2,1,2,1,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key611
theorem key646 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(2,2)] [3,2,4,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key646
theorem key647 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)] [3,2,4,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key647
theorem key704 : claim [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)] [5,4,0,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key704
theorem key706 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)] [5,4,0,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[2,2,1,2,1,1],[3,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key706
theorem key733 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,3)] [5,4,0,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,2,2,1,1],[2,1,2,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key733
theorem key734 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [5,4,0,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,3,1],[2,1,2,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key734
theorem key735 : claim [(0,0),(0,1),(0,3),(1,0),(1,1),(1,2)] [5,4,0,0,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,2,2,1,1],[2,1,2,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key735
theorem key736 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)] [5,4,0,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,2,2,1,1],[2,1,2,1,2,1],[2,2,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key736
theorem key737 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [5,4,0,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,3,1],[2,1,2,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key737
theorem key739 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,3)] [5,4,0,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[2,2,1,2,1,1],[3,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key739
theorem key740 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [5,4,0,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,1,3,1],[3,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key740
theorem key742 : claim [(0,0),(0,1),(1,0),(1,1),(1,2)] [5,4,0,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[3,2,2,1,1],[4,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key742
theorem key743 : claim [(0,0),(0,1),(1,0),(1,1)] [5,4,0,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[3,2,3,1],[4,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key743
theorem key748 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [5,4,0,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,1,3,1],[2,2,1,2,2],[3,1,1,1,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key748
theorem key750 : claim [(0,0),(0,1),(1,0),(1,1)] [5,4,0,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[2,3,3,1],[3,2,2,2],[4,1,1,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key750
theorem key773 : claim [(0,0),(0,1),(1,0),(1,1),(1,2)] [5,4,0,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[2,3,2,1,1],[3,2,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key773
theorem key836 : claim [(0,0),(0,1),(1,2),(2,0),(2,1),(2,3)] [3,1,5,0,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,1,2,1,2],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key836
theorem key837 : claim [(0,0),(0,1),(1,2),(2,0),(2,1),(2,3)] [3,1,5,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,3,1,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key837
theorem key838 : claim [(0,0),(0,1),(1,2),(2,0),(2,1)] [3,1,5,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,4,1],[2,1,1,3,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key838
theorem key840 : claim [(0,0),(0,1),(1,0),(2,0),(2,1),(2,2)] [3,1,5,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,2,1,2],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key840
theorem key841 : claim [(0,0),(0,1),(1,0),(2,0),(2,1),(2,2)] [3,1,5,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,3,1,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key841
theorem key842 : claim [(0,0),(0,1),(1,0),(2,0),(2,1)] [3,1,5,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,1,4,1],[2,1,1,3,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key842
theorem key847 : claim [(0,0),(0,1),(1,2),(2,0),(2,1)] [3,1,5,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,3,2],[2,1,1,2,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key847
theorem key849 : claim [(0,0),(0,1),(1,1),(2,0),(2,1),(2,2)] [3,1,5,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,3,1,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key849
theorem key850 : claim [(0,0),(0,1),(1,0),(2,0),(2,1)] [3,1,5,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,3,2],[2,1,1,2,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key850
theorem key855 : claim [(0,0),(0,1),(1,1),(2,0),(2,1)] [3,1,5,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,4,1],[2,1,1,3,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key855
theorem key871 : claim [(0,0),(0,1),(1,0),(2,0),(2,1),(2,2)] [3,1,5,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,2,2,1],[2,1,1,1,3,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key871
theorem key1903 : claim [(0,0),(0,1),(0,2),(1,2),(1,3),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key1903
theorem key1905 : claim [(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key1905
theorem key1912 : claim [(0,0),(0,1),(0,2),(1,3),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,1,2,2,1],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key1912
theorem key1914 : claim [(0,0),(0,1),(0,2),(1,0),(1,3),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key1914
theorem key1916 : claim [(0,0),(0,1),(0,2),(1,0),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,2,2,1],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key1916
theorem key1918 : claim [(0,0),(0,1),(1,2),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[2,2,2,2,1],[3,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key1918
theorem key1920 : claim [(0,0),(0,1),(1,0),(1,2),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key1920
theorem key1922 : claim [(0,0),(0,1),(1,0),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[2,2,2,2,1],[3,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key1922
theorem key1985 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key1985
theorem key1987 : claim [(0,0),(0,1),(1,1),(1,2),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key1987
theorem key1989 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key1989
theorem key2005 : claim [(0,0),(0,1),(1,0),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,3,2,2,1],[2,2,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2005
theorem key2161 : claim [(0,2),(1,0),(1,1),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[3,1,2,2,1],[3,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2161
theorem key2162 : claim [(0,2),(1,0),(1,1),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[3,1,2,2,1],[3,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2162
theorem key2178 : claim [(0,1),(0,2),(1,0),(1,1),(2,0),(2,2)] [3,3,3,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,1,2,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2178
theorem key2179 : claim [(0,0),(0,2),(1,0),(1,1),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,2,2,1],[1,2,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2179
theorem key2184 : claim [(0,0),(0,2),(1,0),(1,1),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,1,1,2,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2184
theorem key2190 : claim [(0,0),(1,0),(1,1),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[3,1,2,2,1],[3,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2190
theorem key2212 : claim [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,2,1,1,2],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2212
theorem key2254 : claim [(0,0),(0,1),(1,2),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,3,2,1],[2,1,3,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2254
theorem key2335 : claim [(0,0),(0,1),(1,2),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,3,2,1],[2,1,3,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2335
theorem key2337 : claim [(0,0),(0,1),(1,0),(1,2),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,2,2,1],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2337
theorem key2339 : claim [(0,0),(0,1),(1,0),(1,2),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2339
theorem key2341 : claim [(0,0),(0,1),(1,0),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,3,2,1],[2,1,3,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2341
theorem key2394 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,1,1,1,2,2,1],[1,1,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2394
theorem key2396 : claim [(0,0),(0,1),(1,0),(1,1),(1,2),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2396
theorem key2398 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)] [3,3,3,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,1,2,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2398
theorem key2407 : claim [(0,0),(0,1),(1,0),(1,1),(2,2)] [3,3,3,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,2,1,3],[2,1,1,2,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2407
theorem key2408 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,2)] [3,3,3,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,1,1,2],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2408
theorem key2409 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,2)] [3,3,3,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2409
theorem key2410 : claim [(0,0),(0,1),(1,0),(1,1),(2,0)] [3,3,3,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,2,1,3],[2,1,1,2,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2410
theorem key2414 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(2,2)] [3,3,3,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2414
theorem key2500 : claim [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)] [6,3,0,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2500
theorem key2502 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [6,3,0,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[2,2,2,2,1],[3,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2502
theorem key2503 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [6,3,0,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,3,2,1],[2,1,3,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2503
theorem key2504 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [6,3,0,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,3,2,1],[2,1,3,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2504
theorem key2506 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [6,3,0,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[2,2,2,2,1],[3,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2506
theorem key2508 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [6,3,0,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[3,2,1,2,1],[4,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2508
theorem key2510 : claim [(0,0),(0,1),(1,0),(1,1)] [6,3,0,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[4,2,2,1],[5,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2510
theorem key2545 : claim [(0,0),(0,1),(0,2),(1,0),(1,1)] [6,3,0,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[2,3,1,2,1],[3,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2545
theorem key2547 : claim [(0,0),(0,1),(1,0),(1,1)] [6,3,0,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[3,3,2,1],[4,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2547
theorem key2593 : claim [(0,0),(0,1),(0,2),(1,3),(2,0),(2,1),(2,2)] [4,1,4,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2593
theorem key2595 : claim [(0,0),(0,1),(0,2),(1,0),(2,0),(2,1),(2,2)] [4,1,4,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2595
theorem key2636 : claim [(0,0),(0,1),(0,2),(1,2),(2,0),(2,1),(2,3)] [4,1,4,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2636
theorem key2637 : claim [(0,0),(0,1),(0,2),(1,2),(2,0),(2,1)] [4,1,4,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2637
theorem key2640 : claim [(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(2,2)] [4,1,4,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,1,2,1,2,1,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2640
theorem key2644 : claim [(0,0),(0,1),(0,2),(1,3),(2,0),(2,1),(2,4)] [4,1,4,0,0,0,0,0] [3,3,1,1,1,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2644
theorem key2645 : claim [(0,0),(0,1),(0,2),(1,3),(2,0),(2,1)] [4,1,4,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2645
theorem key2647 : claim [(0,0),(0,1),(0,2),(1,0),(2,0),(2,1),(2,3)] [4,1,4,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2647
theorem key2648 : claim [(0,0),(0,1),(0,2),(1,0),(2,0),(2,1)] [4,1,4,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2648
theorem key2650 : claim [(0,0),(0,1),(1,2),(2,0),(2,1),(2,3)] [4,1,4,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[2,2,1,2,1,1],[3,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2650
theorem key2651 : claim [(0,0),(0,1),(1,2),(2,0),(2,1)] [4,1,4,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,1,3,1],[3,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2651
theorem key2653 : claim [(0,0),(0,1),(1,0),(2,0),(2,1),(2,2)] [4,1,4,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,1,2,1,1],[3,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2653
theorem key2654 : claim [(0,0),(0,1),(1,0),(2,0),(2,1)] [4,1,4,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[2,2,1,3,1],[3,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2654
theorem key2662 : claim [(0,0),(0,1),(0,2),(1,1),(2,0),(2,1)] [4,1,4,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2662
theorem key2664 : claim [(0,0),(0,1),(1,2),(2,0),(2,1)] [4,1,4,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,1,3,1],[2,2,1,2,2],[3,1,1,1,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2664
theorem key2666 : claim [(0,0),(0,1),(1,0),(2,0),(2,1)] [4,1,4,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,3,1,3,1],[2,2,1,2,2],[3,1,1,1,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2666
theorem key2696 : claim [(0,0),(0,1),(0,2),(1,0),(2,0),(2,1)] [4,1,4,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,2,2],[2,1,1,1,1,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2696
theorem key2698 : claim [(0,0),(0,1),(1,0),(2,0),(2,1),(2,2)] [4,1,4,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,1,2,1,1],[2,2,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2698
theorem key2699 : claim [(0,0),(0,1),(1,1),(2,0),(2,1)] [4,1,4,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[2,2,1,3,1],[3,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2699
theorem key2723 : claim [(0,0),(0,1),(1,1),(2,0),(2,1),(2,2)] [4,1,4,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[2,2,1,2,1,1],[3,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2723
theorem key2768 : claim [(0,0),(0,1),(1,0),(1,2),(2,0),(2,1),(2,3)] [3,2,4,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2768
theorem key2776 : claim [(0,0),(0,1),(1,0),(1,2),(2,0),(2,1)] [3,2,4,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,2,2],[2,1,1,1,1,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key2776
theorem key3076 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(2,2)] [2,3,4,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,1,1,2,2,1,1],[1,1,2,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key3076
theorem key3077 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)] [2,3,4,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,1,1,2,3,1],[1,1,2,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key3077
theorem key4599 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,2),(2,3)] [4,3,2,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4599
theorem key4600 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,2)] [4,3,2,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4600
theorem key4634 : claim [(0,0),(0,1),(0,2),(1,1),(1,2),(2,0)] [4,3,2,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,1,2,2,1,2],[1,2,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4634
theorem key4726 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,3)] [4,3,2,0,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,1,2,1,2],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4726
theorem key4727 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,3)] [4,3,2,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4727
theorem key4728 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)] [4,3,2,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,2,1,2],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4728
theorem key4732 : claim [(0,0),(0,1),(1,0),(1,1),(2,2)] [4,3,2,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[2,2,2,1,2],[3,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4732
theorem key4733 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,2)] [4,3,2,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4733
theorem key4734 : claim [(0,0),(0,1),(1,0),(1,1),(2,0)] [4,3,2,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[2,2,2,1,2],[3,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4734
theorem key4738 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1)] [4,3,2,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4738
theorem key4741 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,2)] [4,3,2,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,2,1,1,1],[2,2,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4741
theorem key4742 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)] [4,3,2,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4742
theorem key4746 : claim [(0,0),(0,1),(1,0),(1,1),(2,0)] [4,3,2,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,3,2,1,2],[2,2,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4746
theorem key4998 : claim [(0,0),(0,1),(0,2),(0,3),(1,2),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key4998
theorem key5000 : claim [(0,0),(0,1),(0,2),(1,2),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5000
theorem key5006 : claim [(0,0),(0,1),(0,2),(1,3),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5006
theorem key5008 : claim [(0,0),(0,1),(0,2),(1,0),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5008
theorem key5009 : claim [(0,0),(0,1),(0,3),(1,2),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5009
theorem key5010 : claim [(0,0),(0,1),(0,2),(1,2),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5010
theorem key5012 : claim [(0,0),(0,1),(0,2),(1,0),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5012
theorem key5014 : claim [(0,0),(0,1),(0,2),(1,3),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5014
theorem key5016 : claim [(0,0),(0,1),(0,2),(1,0),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5016
theorem key5018 : claim [(0,0),(0,1),(1,2),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[3,2,1,2,1],[4,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5018
theorem key5020 : claim [(0,0),(0,1),(1,0),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[3,2,1,2,1],[4,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5020
theorem key5069 : claim [(0,0),(0,1),(0,2),(1,0),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,1,1,2,1],[2,2,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5069
theorem key5071 : claim [(0,0),(0,1),(1,1),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[3,2,1,2,1],[4,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5071
theorem key5104 : claim [(0,0),(0,1),(0,2),(1,1),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5104
theorem key5106 : claim [(0,0),(0,1),(1,2),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[2,3,1,2,1],[3,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5106
theorem key5108 : claim [(0,0),(0,1),(1,0),(2,0),(2,1)] [5,1,3,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[2,3,1,2,1],[3,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5108
theorem key5603 : claim [(0,0),(0,1),(0,2),(1,1),(2,0),(2,2)] [4,2,3,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,1,2,2,2,1],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5603
theorem key5621 : claim [(0,0),(0,1),(1,0),(1,2),(2,0),(2,1)] [4,2,3,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,1,1,2,1],[2,2,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5621
theorem key5726 : claim [(0,0),(0,1),(1,2),(2,3),(3,0),(3,1)] [3,1,2,3,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,1,2,2,1],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5726
theorem key5728 : claim [(0,0),(0,1),(1,2),(2,0),(2,3),(3,0),(3,1)] [3,1,2,3,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5728
theorem key5730 : claim [(0,0),(0,1),(1,2),(2,0),(3,0),(3,1)] [3,1,2,3,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,2,2,1],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5730
theorem key5732 : claim [(0,0),(0,1),(1,0),(2,2),(3,0),(3,1)] [3,1,2,3,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,2,2,1],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5732
theorem key5734 : claim [(0,0),(0,1),(1,0),(2,0),(2,2),(3,0),(3,1)] [3,1,2,3,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5734
theorem key5736 : claim [(0,0),(0,1),(1,0),(2,0),(3,0),(3,1)] [3,1,2,3,0,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,1,2,2,1],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5736
theorem key5817 : claim [(0,0),(0,1),(1,2),(2,0),(2,1),(3,0),(3,1)] [3,1,2,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5817
theorem key5819 : claim [(0,0),(0,1),(1,0),(2,1),(2,2),(3,0),(3,1)] [3,1,2,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5819
theorem key5821 : claim [(0,0),(0,1),(1,0),(2,0),(2,1),(3,0),(3,1)] [3,1,2,3,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5821
theorem key5841 : claim [(0,0),(0,1),(1,1),(2,0),(3,0),(3,1)] [3,1,2,3,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,2,2,1],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key5841
theorem key6027 : claim [(0,0),(0,1),(1,2),(2,3),(3,0),(3,1),(3,4)] [3,1,1,4,0,0,0,0] [3,3,1,1,1,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6027
theorem key6028 : claim [(0,0),(0,1),(1,2),(2,3),(3,0),(3,1)] [3,1,1,4,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6028
theorem key6030 : claim [(0,0),(0,1),(1,2),(2,0),(3,0),(3,1),(3,3)] [3,1,1,4,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6030
theorem key6031 : claim [(0,0),(0,1),(1,2),(2,0),(3,0),(3,1)] [3,1,1,4,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6031
theorem key6033 : claim [(0,0),(0,1),(1,0),(2,2),(3,0),(3,1),(3,3)] [3,1,1,4,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6033
theorem key6034 : claim [(0,0),(0,1),(1,0),(2,2),(3,0),(3,1)] [3,1,1,4,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6034
theorem key6036 : claim [(0,0),(0,1),(1,0),(2,0),(3,0),(3,1),(3,2)] [3,1,1,4,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6036
theorem key6037 : claim [(0,0),(0,1),(1,0),(2,0),(3,0),(3,1)] [3,1,1,4,0,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6037
theorem key6049 : claim [(0,0),(0,1),(1,2),(2,1),(3,0),(3,1)] [3,1,1,4,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6049
theorem key6051 : claim [(0,0),(0,1),(1,1),(2,2),(3,0),(3,1)] [3,1,1,4,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6051
theorem key6053 : claim [(0,0),(0,1),(1,0),(2,0),(3,0),(3,1)] [3,1,1,4,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,1,2,2],[2,1,1,1,1,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6053
theorem key6093 : claim [(0,0),(0,1),(1,2),(2,0),(3,0),(3,1)] [3,1,1,4,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,2,2],[2,1,1,1,1,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6093
theorem key6095 : claim [(0,0),(0,1),(1,1),(2,0),(3,0),(3,1),(3,2)] [3,1,1,4,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6095
theorem key6096 : claim [(0,0),(0,1),(1,0),(2,1),(3,0),(3,1)] [3,1,1,4,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6096
theorem key6101 : claim [(0,0),(0,1),(1,1),(2,0),(3,0),(3,1)] [3,1,1,4,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,1,3,1],[2,1,1,1,2,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6101
theorem key6124 : claim [(0,0),(0,1),(1,0),(2,2),(3,0),(3,1)] [3,1,1,4,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,2,2],[2,1,1,1,1,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6124
theorem key6126 : claim [(0,0),(0,1),(1,0),(2,1),(3,0),(3,1),(3,2)] [3,1,1,4,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6126
theorem key6281 : claim [(0,0),(0,1),(1,2),(2,0),(2,1),(3,0),(3,1)] [2,1,3,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,1,1,1,2,2,1],[1,1,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6281
theorem key6286 : claim [(0,0),(0,1),(1,0),(2,0),(2,1),(3,0),(3,1)] [2,1,3,3,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,1,1,1,2,2,1],[1,1,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key6286
theorem key8797 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(2,3),(3,2)] [3,3,2,1,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key8797
theorem key8798 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,2),(3,2)] [3,3,2,1,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key8798
theorem key9438 : claim [(0,0),(0,1),(1,0),(1,1),(2,3),(3,2)] [3,3,2,1,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,2,1,2,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9438
theorem key9439 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,0)] [3,3,2,1,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9439
theorem key9440 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,3),(3,2)] [3,3,2,1,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9440
theorem key9441 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,2),(3,0)] [3,3,2,1,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9441
theorem key9442 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,2)] [3,3,2,1,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9442
theorem key9443 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)] [3,3,2,1,0,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9443
theorem key9447 : claim [(0,0),(0,1),(1,0),(1,1),(2,1),(2,2),(3,0)] [3,3,2,1,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9447
theorem key9448 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,1)] [3,3,2,1,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9448
theorem key9453 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,2)] [3,3,2,1,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9453
theorem key9454 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)] [3,3,2,1,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9454
theorem key9854 : claim [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,2)] [5,3,1,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,1,2,1,1],[2,1,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9854
theorem key9856 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,2)] [5,3,1,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[2,2,1,2,1,1],[3,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9856
theorem key9954 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,3)] [5,3,1,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,2,2,1,1],[2,1,2,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9954
theorem key9955 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)] [5,3,1,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,2,1,1],[2,1,2,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9955
theorem key9957 : claim [(0,0),(0,1),(0,2),(1,0),(1,2),(2,1)] [5,3,1,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,2,2,1,1],[2,2,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9957
theorem key9958 : claim [(0,0),(0,1),(0,3),(1,0),(1,1),(2,2)] [5,3,1,0,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,2,2,1,1],[2,1,2,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9958
theorem key9959 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)] [5,3,1,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,2,1,1],[2,1,2,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9959
theorem key9962 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,3)] [5,3,1,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[2,2,1,2,1,1],[3,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9962
theorem key9963 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)] [5,3,1,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,1,2,1,1],[3,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9963
theorem key9966 : claim [(0,0),(0,1),(1,0),(1,1),(2,2)] [5,3,1,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[3,2,2,1,1],[4,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9966
theorem key9967 : claim [(0,0),(0,1),(1,0),(1,1),(2,0)] [5,3,1,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[3,2,2,1,1],[4,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9967
theorem key9972 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)] [5,3,1,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,1,2,1,1],[2,2,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9972
theorem key9974 : claim [(0,0),(0,1),(1,0),(1,1),(2,1)] [5,3,1,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[3,2,2,1,1],[4,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key9974
theorem key10027 : claim [(0,0),(0,1),(1,0),(1,1),(2,2)] [5,3,1,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[2,3,2,1,1],[3,2,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10027
theorem key10028 : claim [(0,0),(0,1),(1,0),(1,1),(2,0)] [5,3,1,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[2,3,2,1,1],[3,2,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10028
theorem key10093 : claim [(0,0),(0,1),(0,3),(1,0),(1,1),(1,2),(2,2)] [4,4,1,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10093
theorem key10095 : claim [(0,0),(0,1),(1,0),(1,1),(1,2),(2,2)] [4,4,1,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10095
theorem key10302 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,3),(2,2)] [4,4,1,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10302
theorem key10303 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,2)] [4,4,1,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,3,1,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10303
theorem key10340 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,3)] [4,4,1,0,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10340
theorem key10341 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)] [4,4,1,0,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10341
theorem key10368 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)] [4,4,1,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,1,2,1,2,1,1],[1,2,1,1,1,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10368
theorem key10387 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,3),(2,4)] [4,4,1,0,0,0,0,0] [3,3,1,1,1,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10387
theorem key10388 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(1,3),(2,0)] [4,4,1,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10388
theorem key10389 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,3)] [4,4,1,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,3,1,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10389
theorem key10390 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)] [4,4,1,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,3,1,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10390
theorem key10393 : claim [(0,0),(0,1),(1,0),(1,1),(1,2),(2,3)] [4,4,1,0,0,0,0,0] [4,3,1,1,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10393
theorem key10394 : claim [(0,0),(0,1),(1,0),(1,1),(1,2),(2,0)] [4,4,1,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10394
theorem key10395 : claim [(0,0),(0,1),(1,0),(1,1),(2,2)] [4,4,1,0,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,3,1,1],[3,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10395
theorem key10396 : claim [(0,0),(0,1),(1,0),(1,1),(2,0)] [4,4,1,0,0,0,0,0] [6,3,0,0,0,0,0,0] [[2,2,3,1,1],[3,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10396
theorem key10399 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)] [4,4,1,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,2,2,1],[2,1,1,1,3,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10399
theorem key10401 : claim [(0,0),(0,1),(1,0),(1,1),(1,2),(2,0)] [4,4,1,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,2,1,1,1],[2,2,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10401
theorem key10402 : claim [(0,0),(0,1),(1,0),(1,1),(2,1)] [4,4,1,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[2,2,3,1,1],[3,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10402
theorem key10406 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,1)] [4,4,1,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,3,1,1],[2,1,1,2,2,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10406
theorem key10409 : claim [(0,0),(0,1),(1,0),(1,1),(2,2)] [4,4,1,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,3,1,1],[2,2,2,2,1],[3,1,1,3,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10409
theorem key10410 : claim [(0,0),(0,1),(1,0),(1,1),(2,0)] [4,4,1,0,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,3,3,1,1],[2,2,2,2,1],[3,1,1,3,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10410
theorem key10960 : claim [(0,0),(0,1),(1,2),(1,3),(2,2),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10960
theorem key10962 : claim [(0,0),(0,1),(1,0),(1,2),(2,2),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key10962
theorem key11160 : claim [(0,0),(0,1),(1,3),(2,2),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key11160
theorem key11162 : claim [(0,0),(0,1),(1,2),(2,0),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key11162
theorem key11164 : claim [(0,0),(0,1),(1,0),(1,3),(2,2),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key11164
theorem key11166 : claim [(0,0),(0,1),(1,0),(1,2),(2,0),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key11166
theorem key11168 : claim [(0,0),(0,1),(1,0),(2,2),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key11168
theorem key11170 : claim [(0,0),(0,1),(1,0),(2,0),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key11170
theorem key11234 : claim [(0,0),(0,1),(1,1),(1,2),(2,0),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key11234
theorem key11236 : claim [(0,0),(0,1),(1,0),(2,1),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,2,1,2,1],[2,1,2,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key11236
theorem key11288 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key11288
theorem key11290 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(3,1)] [3,2,1,3,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key11290
theorem key12829 : claim [(0,0),(0,1),(0,2),(1,3),(2,2),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12829
theorem key12831 : claim [(0,0),(0,1),(0,2),(1,0),(2,2),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12831
theorem key12838 : claim [(0,0),(0,1),(0,2),(1,2),(2,3),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12838
theorem key12840 : claim [(0,0),(0,1),(0,2),(1,2),(2,0),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12840
theorem key12846 : claim [(0,0),(0,1),(0,2),(1,1),(2,1),(3,0),(3,2)] [4,1,1,3,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,1,2,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12846
theorem key12850 : claim [(0,0),(0,1),(0,2),(1,3),(2,4),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [3,3,1,1,1,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12850
theorem key12852 : claim [(0,0),(0,1),(0,2),(1,3),(2,0),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12852
theorem key12854 : claim [(0,0),(0,1),(0,2),(1,0),(2,3),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12854
theorem key12856 : claim [(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12856
theorem key12858 : claim [(0,0),(0,1),(1,2),(2,3),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [4,3,1,1,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12858
theorem key12860 : claim [(0,0),(0,1),(1,2),(2,0),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12860
theorem key12862 : claim [(0,0),(0,1),(1,0),(2,2),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12862
theorem key12864 : claim [(0,0),(0,1),(1,0),(2,0),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [6,3,0,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12864
theorem key12942 : claim [(0,0),(0,1),(0,2),(1,1),(2,0),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12942
theorem key12944 : claim [(0,0),(0,1),(1,2),(2,0),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,1,1,2,1],[2,2,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12944
theorem key12946 : claim [(0,0),(0,1),(1,0),(2,1),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [5,4,0,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12946
theorem key12987 : claim [(0,0),(0,1),(0,2),(1,0),(2,1),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12987
theorem key12989 : claim [(0,0),(0,1),(1,0),(2,2),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,1,1,2,1],[2,2,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12989
theorem key12991 : claim [(0,0),(0,1),(1,1),(2,0),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [5,4,0,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key12991
theorem key13016 : claim [(0,0),(0,1),(1,0),(2,0),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,3,1,1,2,1],[2,2,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key13016
theorem key13047 : claim [(0,0),(0,1),(1,2),(2,1),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key13047
theorem key13049 : claim [(0,0),(0,1),(1,1),(2,2),(3,0),(3,1)] [4,1,1,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[2,2,1,1,2,1],[3,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key13049
theorem key13351 : claim [(0,0),(0,1),(1,1),(2,0),(2,2),(3,0),(3,1)] [3,1,2,3,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key13351
theorem key14680 : claim [(0,0),(0,1),(1,0),(1,1),(2,1),(2,2)] [4,3,2,0,0,0,0,0] [4,4,1,0,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key14680
theorem key14710 : claim [(0,0),(0,1),(1,0),(1,1),(2,2)] [3,3,3,0,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,2,2,1,3],[2,1,1,2,3]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key14710
theorem key16461 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,3)] [3,3,1,2,0,0,0,0] [3,3,1,2,0,0,0,0] [[1,2,2,1,1,2],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key16461
theorem key16462 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,0),(3,3)] [3,3,1,2,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key16462
theorem key16463 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,0)] [3,3,1,2,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,2,1,1,2],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key16463
theorem key16464 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,2)] [3,3,1,2,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,2,1,1,2],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key16464
theorem key16465 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(3,2)] [3,3,1,2,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key16465
theorem key16466 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)] [3,3,1,2,0,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,2,1,1,2],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key16466
theorem key16471 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,0),(3,1)] [3,3,1,2,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key16471
theorem key16472 : claim [(0,0),(0,1),(1,0),(1,1),(2,1),(3,0),(3,2)] [3,3,1,2,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key16472
theorem key16473 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(3,1)] [3,3,1,2,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key16473
theorem key16476 : claim [(0,0),(0,1),(1,0),(1,1),(2,1),(3,0)] [3,3,1,2,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,2,1,1,2],[2,1,1,2,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key16476
theorem key16480 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,1),(3,2)] [3,3,1,2,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key16480
theorem key21281 : claim [(0,0),(0,1),(1,2),(2,3),(3,4),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [3,3,1,1,1,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21281
theorem key21283 : claim [(0,0),(0,1),(1,2),(2,3),(3,0),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21283
theorem key21285 : claim [(0,0),(0,1),(1,2),(2,0),(3,3),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21285
theorem key21287 : claim [(0,0),(0,1),(1,2),(2,0),(3,0),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21287
theorem key21289 : claim [(0,0),(0,1),(1,0),(2,2),(3,3),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21289
theorem key21291 : claim [(0,0),(0,1),(1,0),(2,2),(3,0),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21291
theorem key21293 : claim [(0,0),(0,1),(1,0),(2,0),(3,2),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21293
theorem key21295 : claim [(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21295
theorem key21393 : claim [(0,0),(0,1),(1,2),(2,1),(3,0),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21393
theorem key21395 : claim [(0,0),(0,1),(1,1),(2,2),(3,0),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21395
theorem key21397 : claim [(0,0),(0,1),(1,0),(2,0),(3,1),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21397
theorem key21454 : claim [(0,0),(0,1),(1,2),(2,0),(3,1),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21454
theorem key21456 : claim [(0,0),(0,1),(1,1),(2,0),(3,2),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21456
theorem key21458 : claim [(0,0),(0,1),(1,0),(2,1),(3,0),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21458
theorem key21490 : claim [(0,0),(0,1),(1,1),(2,0),(3,0),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21490
theorem key21524 : claim [(0,0),(0,1),(1,0),(2,2),(3,1),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21524
theorem key21526 : claim [(0,0),(0,1),(1,0),(2,1),(3,2),(4,0),(4,1)] [3,1,1,1,3,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,1,1,2,1],[2,1,1,1,1,1,2]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key21526
theorem key22804 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,3),(3,2)] [4,3,1,1,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key22804
theorem key22805 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(3,2)] [4,3,1,1,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key22805
theorem key22851 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,2),(3,3)] [4,3,1,1,0,0,0,0] [3,3,2,1,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key22851
theorem key22852 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,2),(3,0)] [4,3,1,1,0,0,0,0] [4,3,2,0,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key22852
theorem key22886 : claim [(0,0),(0,1),(0,2),(1,1),(1,2),(2,0),(3,0)] [4,3,1,1,0,0,0,0] [3,3,3,0,0,0,0,0] [[1,1,2,2,1,1,1],[1,2,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key22886
theorem key23015 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,3),(3,4)] [4,3,1,1,0,0,0,0] [3,3,1,1,1,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23015
theorem key23016 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,3),(3,0)] [4,3,1,1,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23016
theorem key23017 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(3,3)] [4,3,1,1,0,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23017
theorem key23018 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(3,0)] [4,3,1,1,0,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23018
theorem key23023 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,3)] [4,3,1,1,0,0,0,0] [4,3,1,1,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23023
theorem key23024 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,0)] [4,3,1,1,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23024
theorem key23025 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,2)] [4,3,1,1,0,0,0,0] [5,3,1,0,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23025
theorem key23026 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)] [4,3,1,1,0,0,0,0] [6,3,0,0,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23026
theorem key23030 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,0)] [4,3,1,1,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23030
theorem key23033 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,0)] [4,3,1,1,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,2,1,1,1],[2,2,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23033
theorem key23034 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,1)] [4,3,1,1,0,0,0,0] [5,4,0,0,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23034
theorem key23038 : claim [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(3,1)] [4,3,1,1,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,1,2,1,1,1],[2,1,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23038
theorem key23041 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,2)] [4,3,1,1,0,0,0,0] [4,4,1,0,0,0,0,0] [[1,3,2,1,1,1],[2,2,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23041
theorem key23042 : claim [(0,0),(0,1),(1,0),(1,1),(2,1),(3,0)] [4,3,1,1,0,0,0,0] [5,4,0,0,0,0,0,0] [[2,2,2,1,1,1],[3,1,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23042
theorem key23046 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)] [4,3,1,1,0,0,0,0] [5,4,0,0,0,0,0,0] [[1,3,2,1,1,1],[2,2,1,2,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key23046
theorem key27063 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,3),(4,4)] [3,3,1,1,1,0,0,0] [3,3,1,1,1,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27063
theorem key27064 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,3),(4,0)] [3,3,1,1,1,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27064
theorem key27065 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,0),(4,3)] [3,3,1,1,1,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27065
theorem key27066 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,0),(4,0)] [3,3,1,1,1,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27066
theorem key27067 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,2),(4,3)] [3,3,1,1,1,0,0,0] [4,3,1,1,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27067
theorem key27068 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,2),(4,0)] [3,3,1,1,1,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27068
theorem key27069 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,2)] [3,3,1,1,1,0,0,0] [5,3,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27069
theorem key27070 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)] [3,3,1,1,1,0,0,0] [6,3,0,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27070
theorem key27075 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,1),(4,0)] [3,3,1,1,1,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27075
theorem key27076 : claim [(0,0),(0,1),(1,0),(1,1),(2,1),(3,2),(4,0)] [3,3,1,1,1,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27076
theorem key27077 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,1)] [3,3,1,1,1,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27077
theorem key27082 : claim [(0,0),(0,1),(1,0),(1,1),(2,2),(3,0),(4,1)] [3,3,1,1,1,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27082
theorem key27083 : claim [(0,0),(0,1),(1,0),(1,1),(2,1),(3,0),(4,2)] [3,3,1,1,1,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27083
theorem key27084 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,1),(4,0)] [3,3,1,1,1,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27084
theorem key27087 : claim [(0,0),(0,1),(1,0),(1,1),(2,1),(3,0),(4,0)] [3,3,1,1,1,0,0,0] [5,4,0,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27087
theorem key27092 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,2),(4,1)] [3,3,1,1,1,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27092
theorem key27093 : claim [(0,0),(0,1),(1,0),(1,1),(2,0),(3,1),(4,2)] [3,3,1,1,1,0,0,0] [4,4,1,0,0,0,0,0] [[1,2,2,1,1,1,1],[2,1,1,2,1,1,1]] := by
  unfold claim; apply checked; decide +kernel
#print axioms key27093
end Alloc
