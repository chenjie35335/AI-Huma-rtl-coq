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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
Module SqNextFields.
Section Net.
Variables d st : State.
Hypothesis H : observed d st.
Lemma extract t o k w : SqNextEntries.ok t -> at_offset t o = Some (k,w) ->
 0 < w /\ cut (pack st t) o w = word st k.
Proof.
 revert o. induction t as [x y|a A c C];intros o T E.
 - cbn [at_offset] in E. destruct (o =? 0) eqn:F;[|discriminate].
   apply Z.eqb_eq in F. inversion E;subst.
   pose proof (SqNextEntries.positive _ T) as P. cbn [StqPack.size] in P.
   split;[exact P|]. rewrite cut_zero by lia.
   exact (Z.mod_small _ _ (proj1 (SqNextEntries.evaluate d st _ H T))).
 - pose proof (SqNextEntries.divide _ _ T) as [X [Y _]].
   pose proof (SqNextEntries.positive _ X). pose proof (SqNextEntries.positive _ Y).
   cbn [at_offset] in E. cbn [pack].
   destruct (o <? StqPack.size c) eqn:F.
   + destruct (C _ Y E) as [P Q].
     destruct (SqNextEntries.leaf_bits st c o k w Y E) as [U [V _]].
     split;[exact P|]. rewrite cut_split by lia. now rewrite F.
   + destruct (A _ X E) as [P Q].
     destruct (SqNextEntries.leaf_bits st a _ k w X E) as [U [V _]].
     split;[exact P|]. rewrite cut_split by lia. now rewrite F.
Qed.
Lemma read b l o k w : (b<8)%nat -> (l<16)%nat ->
 at_offset (layout b l) o = Some (k,w) ->
 cut (entry st b l) o w = word st k.
Proof. intros B L O. exact (proj2 (extract _ _ _ _ (SqNextEntries.valid b l B L) O)). Qed.
Definition kind b l := start b l+15.
Definition flush b l := start b l+7.
Definition instruction b l := start b l+5.
Definition pending b l := start b l+19.
Lemma fields i b l : (b<8)%nat -> (l<16)%nat ->
 word st (Dest.row i) = entry st b l ->
 Npc.ty st i = word st (kind b l) /\
 RobFlags.on st i 5 = (word st (flush b l) =? 1) /\
 cut (word st (Dest.row i)) 114 32 = word st (instruction b l) /\
 cut (word st (Dest.row i)) 16 3 = word st (pending b l).
Proof.
 intros B L R. unfold Npc.ty,RobFlags.on,pick. cbn [Npc.rob RobFlags.row offset key]. rewrite R.
 exact (conj (read b l 0 (kind b l) 5 B L eq_refl)
   (conj (f_equal (fun v => v =? 1) (read b l 5 (flush b l) 1 B L eq_refl))
   (conj (read b l 114 (instruction b l) 32 B L eq_refl)
   (read b l 16 (pending b l) 3 B L eq_refl)))).
Qed.
End Net.
End SqNextFields.
