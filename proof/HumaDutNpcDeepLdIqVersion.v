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

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqRatAlign
 HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQPlain HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqDataVersion.

From Huma Require Import HumaDutRobDonePhysical HumaDutWbRobGeneration.
From Huma Require Import HumaDutEdge HumaDutRobDoneSpan HumaDutPriority.

From Huma Require Import HumaDutStqFastTypeQBHeldQuietRat HumaDutFrontRetired.
From Huma Require Import HumaDutCsrPathIqRatFlow HumaDutWbRobCommit HumaDutRetire HumaDutWbRobLatest
 HumaDutRobDoneHistory HumaDutNpcDeepTagUnited HumaDutStqFastTypeQBHeldQuiet
 HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldWideTime HumaDutStqFastTypeQBHeldSeedOnce
 HumaDutPipelinePending HumaDutPipelineJoint HumaDutStqFastHistory.
Module NpcDeepLdIqVersion.
Import WbRobRetained StqDataVersion StqFastTypeQBHeldTime.
Section Age.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j i t m:nat).
Hypotheses (L:DutTrace.legal init env s (S j))
 (E:Priority.event (env j) (env(S j)) (fst(s j)) i)
 (I:(i<8)%nat) (N:StqFastTypeQPlain.no_atomic s (S j))
 (D:WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m).
Let Lj:=DutEdge.previous _ _ _ _ L.
Let Nj:=PipelineJoint.plain s (S j) j N (Nat.le_succ_diag_r j).
Lemma generation : WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) i) t m.
Proof.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ Lj Nj (FrontRetired.pending _ _ _ _ Lj Nj))) as G.
 destruct (RobHistory.event_source _ _ _ _ _ L E G i (Nat.le_refl i)) as [[|d] [[A [C U]] [B M]]].
 - pose proof (proj1 (C O ltac:(lia))) as R.
   exfalso. clear -R L. pose proof L as LL. destruct LL as (x & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ R Z).
 - assert (d=t).
   { exact (WbRobLatest.unique s j _ d t (conj A (conj B U)) (proj1 D)). }
   subst d. exact (conj (conj A (conj C U)) (proj2 D)).
Qed.
Lemma power q : (S t<=q<=j)%nat -> DutTrace.signal (env q) reset_n_id 1 1.
Proof.
 intro Q. destruct (Nat.eq_dec q j) as [->|K];[exact (proj1 (proj2 E))|].
 exact (proj1 (proj1 (proj2 (proj1 generation)) q ltac:(lia))).
Qed.
Lemma quiet k r : 0<r<32 -> (S t<k)%nat ->
 let v:=version (fst(s j)) j i r in StqFastTypeQBHeldOnceEdge.quiet s k (fst v) (snd v).
Proof.
 intros R K v p Q n A B.
 pose proof (bounded (fst(s j)) j i r) as J. fold v in J.
 destruct (Frame.at_edge _ _ _ _ Lj) as [e H].
 assert (T:CsrPathIqOrdered.retired s j i)
   by (split;[lia|exact (proj1 (proj2 (RobSpan.spec _ _ H) i) (proj2 (proj2 E)))]).
 assert (V:CsrPathIqRatFlow.read s j i r=snd v).
 { unfold v. clear -Lj I R J Q. destruct j;[lia|]. exact (CsrPathIqRatAlign.version _ _ _ _ _ r Lj I R). }
 rewrite <- V.
 refine (StqFastTypeQBHeldQuietRat.clean init env s (S j) j i t m (S p) n L N
    (FrontRetired.pending _ _ _ _ L N) ltac:(lia) _ T generation A _ j ltac:(lia) i r ltac:(lia) ltac:(intros;lia) R).
 - intros u F. apply StqFastTypeQBHeldQuiet.rst. apply power;lia.
 - intros d l [[W [_ X]] _]. destruct (Nat.eq_dec d (Nat.pred p)) as [Y|Y];[lia|].
   specialize (X p ltac:(lia)). congruence.
Qed.
Lemma timing k v : (S t<k<v /\ v<=j)%nat ->
 ready env s k v /\ StqFastHistory.active s k v.
Proof.
 intros T. split.
 - intros p Q. destruct (proj1 (proj2 (proj1 generation)) p ltac:(lia)) as [R [F _]]. exact (conj R F).
 - intros p Q. apply (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ p Lj ltac:(lia))).
   apply power;lia.
Qed.
Lemma once_at k r : 0<r<32 -> (S t<k)%nat ->
 let v:=version (fst(s j)) j i r in
 (k<fst v)%nat -> snd v<>0 ->
 StqFastTypeQBHeldWideTime.pressure s k (snd v) (fst v) ->
 StqFastTypeQBHeldSeedOnce.pending s k (snd v) ->
 once s k (snd v) (fst v).
Proof.
 intros R K v P V W X.
 pose proof (bounded (fst(s j)) j i r) as J. fold v in J.
 pose proof (prefix _ _ _ _ _ Lj J) as T.
 exact (StqFastTypeQBHeldSeedOnce.reduce init env s k (snd v) (fst v) T
   (proj2 (PipelinePending.combined _ _ _ _ T (PipelineJoint.plain _ _ _ Nj J)))
   ltac:(lia) V (power (Nat.pred k) ltac:(lia)) (proj1 (timing k (fst v) ltac:(lia))) W (quiet k r R K) X).
Qed.
End Age.
End NpcDeepLdIqVersion.
