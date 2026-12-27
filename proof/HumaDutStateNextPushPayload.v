From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutStateNextSeedRows HumaDutStateNextArray HumaDutStateNextWindow
 HumaDutStateNextDepth HumaDutStateNextReuse HumaDutResetPropagate HumaDutPack
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutEdgeRetire.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutStateNextSeed.
From Huma Require Import HumaDutStateNextPool HumaDutSelect HumaDutStqWrite.
From Huma Require Import HumaDutExLoadAgCheck HumaDutStq.
From Huma Require Import HumaDutStateNextPush HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPushGate HumaDutStateNextPriority HumaDutStateNextCondition
 HumaDutStateNextStep LatestVisibleWrite HumaDutStateNextPoolHistory.
From Huma Require Import HumaDutStateNextPushEnable HumaDutRobDoneBase HumaDutRobDoneTally
 HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStateNextPushIndex.
From Huma Require Import HumaDutReadZero HumaDutStateNextMap HumaDutDest.
From Huma Require Import HumaDutStateNextPushTree HumaDutStateNextPushEnable.
From Huma Require Import HumaDutStateNextPushSelect HumaDutStateNextMerge HumaDutWbBase.
Module StateNextPushPayload.
Import Frame NativeStore Bus StateNextPush StateNextPool MatchExtract ReadZero StateNextMap StateNextPushTree.
Import Pack StateNextPriority StateNextPushGate StateNextStep Select.
Definition released st i:=pick st 7 (old i).
Definition winner st j:=find (pulse st j) (newest 8).
Lemma old_ok i:(i<8)%nat -> proper 7 (old i).
Proof. do 8 (destruct i;[intro;split;[vm_compute;auto|cbn;lia]|]);lia. Qed.
Section Run.
Variables d st:State.
Variable j:Z.
Hypotheses (H:observed d st) (J:0<=j<128).
Let w:=winner st j.
Lemma chosen i : (i<8)%nat ->
 good d st 7 (op (part j i)) (if use_slot w i then released st (7-i) else 0).
Proof.
 intro I. destruct (StateNextPushSelect.tree j J) as (_ & _ & Lo & Mask & _).
 destruct (priority (pulse st j)) as [B [Act Bit]].
 pose proof (StateNextPushSelect.priority_value _ _ H _ J) as Low.
 apply (StateNextMerge.masked_pin _ _ H _ _ _ _ _ (Mask i I)).
 - exact (good_tap _ _ H 7 _ ltac:(lia) (old_ok (7-i) ltac:(lia))).
 - assert (P:proper 1 (choose j i)).
   { split;[exact (width_of _ _ _ Lo)|]. cbn [choose t offset size]. lia. }
   rewrite (proj2 (good_tap _ _ H 1 _ ltac:(lia) P)).
   unfold pick,choose,t. cbn [key offset]. unfold word.
   rewrite (WbBase.observed_pin d st _ _ _ Low). unfold w,winner. rewrite <- (Bit i I). reflexivity.
Qed.
Definition partial n :=
  match w with None => 0 | Some i => if Nat.leb (7-i) n then released st i else 0 end.
Lemma win_bound i : w = Some i -> (i<8)%nat.
Proof. intro E. apply find_some in E as [T _]. cbn [newest In] in T. intuition lia. Qed.
Lemma aggregate n : (n<8)%nat ->
  good d st 7 (op (result j n)) (partial n).
Proof.
  induction n as [|n IH];intro I.
  - pose proof (chosen 0 ltac:(lia)) as C. unfold partial. destruct w as [i|] eqn:E;[|exact C].
    pose proof (win_bound _ E). cbn [use_slot Nat.sub] in C.
    destruct (Nat.eq_dec i 7) as [->|N];[exact C|].
    rewrite (proj2 (Nat.eqb_neq _ _) N) in C.
    rewrite (proj2 (Nat.leb_gt (7-i) 0) ltac:(lia)). exact C.
  - destruct (StateNextPushSelect.tree j J) as (_ & _ & _ & _ & Steps & _).
    specialize (IH ltac:(lia)). pose proof (chosen (S n) I) as C.
    assert (T : partial n + (if use_slot w (S n) then released st (7-S n) else 0) = partial (S n) /\
       (partial n = 0 \/ (if use_slot w (S n) then released st (7-S n) else 0) = 0)).
    { unfold partial,use_slot. destruct w as [i|] eqn:E;[|auto].
      pose proof (win_bound _ E).
      destruct (Nat.eqb i (7-S n)) eqn:K, (Nat.leb (7-i) n) eqn:A, (Nat.leb (7-i) (S n)) eqn:B;
        repeat match goal with
        | U:Nat.leb _ _ = true |- _ => apply Nat.leb_le in U
        | U:Nat.leb _ _ = false |- _ => apply Nat.leb_gt in U
        | U:Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in U
        | U:Nat.eqb _ _ = false |- _ => apply Nat.eqb_neq in U
        end; try lia; subst;auto. }
    rewrite <- (proj1 T). exact (StateNextMerge.merge_pin _ _ H _ _ _ _ _ (Steps n ltac:(lia)) IH C (proj2 T)).
Qed.
Theorem selected i : w=Some i -> word st (update j)=released st i.
Proof.
 intro W. pose proof (win_bound _ W) as I.
 destruct (aggregate 7 ltac:(lia)) as [_ E].
 unfold partial in E. rewrite W,(proj2 (Nat.leb_le (7-i) 7) ltac:(lia)) in E.
 destruct (StateNextPushSelect.tree j J) as (_ & _ & _ & _ & _ & R).
 rewrite <-R. unfold word. rewrite (WbBase.observed_pin d st _ _ _ E). reflexivity.
Qed.
End Run.
End StateNextPushPayload.
