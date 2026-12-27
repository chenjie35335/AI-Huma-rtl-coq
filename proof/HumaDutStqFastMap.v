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
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataStage HumaDutStqDataSource HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataIssue
 HumaDutStqDataLive HumaDutStqDataProducer HumaDutStqDataResolve HumaDutArbReplay.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory HumaDutPrf HumaDutPrfBank HumaDutStqDataWitness.
From Huma Require Import HumaDutArbInteger HumaDutArbResults HumaDutArbExec HumaDutArbIssue
  HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive HumaDutWbRobReply
  HumaDutStqDataTag HumaDutStqDataMatchTag HumaDutStqDataVersion.
Import LoadLogic.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextPlan HumaDutStateNextRefine
 HumaDutStateNextStep HumaDutStateNextHistory HumaDutStateNextCondition HumaDutPrfPort
 HumaDutStqDataArch HumaDutStqDataFold.
Module StqFastMap.
Import StateNextTimeline StateNextPlan StateNextRefine StqDataVersion.
Lemma mapped {A B:Type} (f g : A -> B) xs :
 map f xs = map g xs -> Forall (fun x => f x = g x) xs.
Proof.
 induction xs;[constructor|]. cbn. intro E. injection E. intros. constructor;auto.
Qed.
Lemma pins :
 Forall (fun y => PrfPort.tag (snd y) =
   PrfPort.tag (StqDataArch.port_at (StqDataArch.entry_at (regno (fst y))))) paths.
Proof.
 apply (mapped (fun y=>PrfPort.tag (snd y))
  (fun y=>PrfPort.tag (StqDataArch.port_at (StqDataArch.entry_at (regno (fst y)))))).
 reflexivity.
Qed.
Lemma architectural start env snapshots k r :
 DutTrace.legal start env snapshots (S k) -> 0<r<32 ->
 StqDataArch.tag_at (fst (snapshots (S k))) r = last_tag env snapshots r k.
Proof.
 intros L A. destruct (proj1 (all_registers _) A) as (y & I & <-).
 unfold StqDataArch.tag_at. rewrite <- (proj1 (Forall_forall _ _) pins _ I).
 exact (StateNextTimeline.tag _ _ _ _ _ L I).
Qed.
Definition previous (env:nat->State) (snapshots:nat->IFF) k r p h :=
 (p<=k)%nat /\ word (env p) reset_n_id = 1 /\
 StateNextCondition.winner (fst (snapshots p)) r = Some h /\
 forall n, (p<n<=k)%nat -> rename_event env snapshots r n = None.
Lemma chosen env snapshots k r p h :
 previous env snapshots k r p h ->
 last_tag env snapshots r k = Prf.preg (fst (snapshots p)) h.
Proof.
 induction k as [|k IH];intros (B & R & P & Q).
 - assert (p=O) as E by lia. subst p. unfold last_tag. cbn [StateNextStep.newest latest].
   unfold rename_event. rewrite R,Z.eqb_refl,P. reflexivity.
 - unfold last_tag. cbn [StateNextStep.newest latest].
   destruct (Nat.eq_dec p (S k)) as [->|N].
   + unfold rename_event. rewrite R,Z.eqb_refl,P. reflexivity.
   + rewrite (Q (S k) ltac:(lia)). apply IH. split;[lia|]. split;[exact R|]. split;[exact P|].
     intros. apply Q. lia.
Qed.
Lemma none prev k i r :
 (forall h, (h<i)%nat -> StqDataFold.hit prev h r = false) ->
 version prev (S k) i r = (k,StqDataArch.tag_at prev r).
Proof.
 induction i as [|i IH];[reflexivity|]. intro Q. cbn [version].
 rewrite (Q i ltac:(lia)). apply IH. intros. apply Q. lia.
Qed.
Theorem before start env snapshots k i x p h :
 DutTrace.legal start env snapshots (S k) ->
 let r:=bitSlice x 20 25 in let prev:=fst (snapshots (S k)) in
 0<r<32 -> (forall l, (l<i)%nat -> StqDataFold.hit prev l r = false) ->
 previous env snapshots k r p h ->
 rs2 prev (S k) i x = (k,Prf.preg (fst (snapshots p)) h).
Proof.
 intros L r prev R Q P. unfold rs2. fold r. rewrite (proj2 (Z.eqb_neq r 0) ltac:(lia)).
 rewrite (none _ _ _ _ Q). unfold prev.
 rewrite (architectural _ _ _ _ _ L R),(chosen _ _ _ _ _ _ P). reflexivity.
Qed.
End StqFastMap.
