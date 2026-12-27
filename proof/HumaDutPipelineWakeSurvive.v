From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqRatAlign HumaDutStqFastTypeQPlain
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqDataVersion.

From Huma Require Import HumaDutRobDonePhysical HumaDutWbRobGeneration.
From Huma Require Import HumaDutEdge HumaDutRobDoneSpan HumaDutPriority.

From Huma Require Import HumaDutStqFastTypeQBHeldQuietRat HumaDutFrontRetired.
From Huma Require Import HumaDutCsrPathIqRatFlow HumaDutRobDoneHistory HumaDutNpcDeepTagUnited
 HumaDutStqFastTypeQBHeldQuiet HumaDutPipelineJoint.
From Huma Require Import HumaDutNpcDeepLdIqVersion HumaDutCsrPathIqPairSource
 HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBBirth HumaDutStateNextLocal HumaDutRobDoneSurvivor
 HumaDutNpcDeepTagOrder HumaDutStqFastTypeQRing HumaDutPipelineCarryAge HumaDutCsrPathIqOrdered
 HumaDutWbRobEnqueue.
Module PipelineWakeSurvive.
Import WbRobRetained StqDataVersion NpcDeepLdIqVersion StqFastTypeQBOrder.
Section Age.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j i t m:nat).
Hypotheses (L:DutTrace.legal init env s (S j))
 (E:Priority.event (env j) (env(S j)) (fst(s j)) i)
 (I:(i<8)%nat) (N:StqFastTypeQPlain.no_atomic s (S j))
 (D:WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m).
Let Lj:=DutEdge.previous _ _ _ _ L.
Let Nj:=PipelineJoint.plain s (S j) j N (Nat.le_succ_diag_r j).
Lemma prior q n r :
 (S t<q<j)%nat -> 0<r<32 -> StateNextLocal.reserved (fst(s q)) n ->
 recorded_tag (fst(s q)) n=snd (version (fst(s j)) j i r) ->
 exists u l,StqFastTypeQBBirth.branch env s q n (S u) l /\ younger u l t m.
Proof.
 intros Q R A Eq.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ Lj Nj (FrontRetired.pending _ _ _ _ Lj Nj))) as G.
 pose proof (prefix _ _ _ _ q Lj ltac:(lia)) as P.
 pose proof (proj1 (CsrPathIqPairSource.active env _ _ _ A)) as Res.
 pose proof (RobHistory.resident_source _ _ _ _ _ P ltac:(lia) ltac:(intros z X;apply G;lia) Res) as S0.
 destruct (WbRobGeneration.source _ _ _ _ _ P S0) as (u&l&C&F).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S u) P ltac:(pose proof (proj1 C);lia))) as [e H0].
 assert (M0:WbRobNonzero.allocated_lane s q n u l).
 { split;[|exact F]. destruct C as [B [_ Z]]. split;[exact B|].
   split;[exact (proj1 (WbRobEnqueue.selected _ _ _ _ H0 (proj1 Res) F))|exact Z]. }
 assert (Old:younger u l t m \/ (t<u \/ t=u /\ m<=l)%nat) by (unfold younger;lia).
 destruct Old as [Y|Y];[exists u,l;exact (conj (conj C F) Y)|].
 exfalso. destruct (Frame.at_edge _ _ _ _ Lj) as [d H].
 assert (T:CsrPathIqOrdered.retired s j i)
    by (split;[lia|exact (proj1 (proj2 (RobSpan.spec _ _ H) i) (proj2 (proj2 E)))]).
 assert (V:CsrPathIqRatFlow.read s j i r=snd (version (fst(s j)) j i r))
  by (clear -Lj I R Q;destruct j;[lia|];exact (CsrPathIqRatAlign.version _ _ _ _ _ r Lj I R)).
 rewrite <-V in Eq.
 refine (StqFastTypeQBHeldQuietRat.clean_lane init env s (S j) j i t m q n L N
    (FrontRetired.pending _ _ _ _ L N) ltac:(lia) _ T (generation _ _ _ _ _ _ _ L E I N D) A _ j ltac:(lia) i r ltac:(lia) ltac:(intros;lia) R Eq).
 try (intros z Z;apply StqFastTypeQBHeldQuiet.rst;exact (power init env s j i t m L E I N D z ltac:(lia))).
 intros a b M. destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P M M0) as [-> ->]. exact Y.
Qed.
Theorem after q n r :
 (S t<q<j)%nat -> 0<r<32 -> StateNextLocal.reserved (fst(s q)) n ->
 recorded_tag (fst(s q)) n=snd (version (fst(s j)) j i r) ->
 StateNextLocal.in_window (fst(s(S q))) n.
Proof.
 intros Q R A Eq.
 pose proof (generation _ _ _ _ _ _ _ L E I N D) as Br.
 destruct (prior q n r Q R A Eq) as (u&l&B&Y).
 pose proof (prefix _ _ _ _ (S q) Lj ltac:(lia)) as P.
 pose proof (DutEdge.previous _ _ _ _ P) as Pq.
 pose proof (proj1 (CsrPathIqPairSource.active env _ _ _ A)) as Res.
 pose proof (proj1 (proj2 (proj1 Br)) q ltac:(lia)) as [Pow [F C]].
 assert (Order:StqFastTypeQRing.age (fst(s q)) n<=StqFastTypeQRing.age (fst(s q)) (RobPhysical.index (fst(s j)) i)).
 { apply Z.nlt_ge. intro W.
   pose proof (NpcDeepTagOrder.ordered init env s q (RobPhysical.index (fst(s j)) i) n
     (S t) m (S u) l Pq (conj (CsrPathIqOrdered.truncate env s (S t) q j _ ltac:(lia) (proj1 Br)) (proj2 Br)) B W) as O.
   unfold younger in *. lia. }
 destruct (PipelineCarryAge.advance _ _ _ _ _ _ P ltac:(lia) Pow
    (power init env s j i t m L E I N D (S q) ltac:(lia)) F C Res Order (or_introl (proj2 (proj2 (proj1 A))))) as [_ [[X Z] _]].
 exact (proj2 (RobSurvivor.member _ _ X) Z).
Qed.
End Age.
End PipelineWakeSurvive.
