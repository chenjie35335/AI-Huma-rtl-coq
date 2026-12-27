From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobStep HumaDutWbRobRest.
From Huma Require Import HumaDutWbRobKeep HumaDutWbRobPending HumaDutWbRobCapture HumaDutWbRobEdge HumaDutWbRobRetained HumaDutRobDoneIndex.
Module CsrPathPendingBit.
Import WbRobMask WbRobStep WbRobRest Select WbRobRetained.
Local Notation net := (row_at cells).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Variable b : Z.
Definition done l := Z.testbit (pending st (Next l)) b = false.
Lemma advance l u :
  WbRobRest.path net l u -> atwidth l 7 -> done l ->
  atwidth (out (port u)) 7 /\ done (out (port u)).
Proof.
  intros (T & M & D & F & O) R Done.
  pose proof (width_of _ _ _ O) as U. split; [exact U|].
  destruct (joined _ _ H _ _ _ (WbRobKeep.mask_value _ _ H _ _ _ M R D) F) as [y [Y K]].
  pose proof (tap_bit d st H _ _ _ T) as B.
  destruct (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ O ltac:(lia) B Y
    (PhysicalPc.get _ _ H _ _ _ _ R)) as [_ V].
  change (rd d st (id (out (port u))) = value 7
    (if flag st (id (change_en u)) then y else word st (id l))) in V.
  rewrite (proj1 (typed d st H _ _ _ _ U)) in V.
  unfold done. cbn [pending]. unfold word at 1. rewrite V.
  destruct (flag st (id (change_en u)));[|exact Done].
  change (Z.testbit (bitSlice y 4 7) b = false). rewrite K,Z.land_spec.
  unfold done in Done. now rewrite Done.
Qed.
Lemma all_ports l us z :
  later net l us z -> atwidth l 7 -> done l -> done z.
Proof.
  revert l. induction us as [|u us IH];[intros l ->;auto|].
  intros l [P Q] R S. destruct (advance _ _ P R S) as [T U]. exact (IH _ Q T U).
Qed.
End Run.
Lemma step start env s j n b :
 DutTrace.legal start env s (S j) -> (n<128)%nat ->
 WbRobEdge.replaced (fst(s j)) n=false ->
 Z.testbit (RobIndex.phy_pending (fst(s j)) n) b=false ->
 Z.testbit (RobIndex.phy_pending (fst(s(S j))) n) b=false.
Proof.
 intros L N R X. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (WbRobEdge.physical n N) as A.
 pose proof (WbRobCapture.outcome _ _ _ _ _ _ L A) as E. cbv zeta in E.
 unfold WbRobEdge.replaced in R. rewrite E,R. destruct (flag _ _);[|apply Z.bits_0].
 destruct A as (I&T&U&_). unfold WbRobCapture.remaining. apply (all_ports _ _ H b _ _ _ U T).
 assert (Q:Z.testbit (WbRobPending.residual (fst(s j)) n) b=false).
 { rewrite (WbRobPending.exact_mask d _ H _ N). destruct (WbRobPending.any_hit _ _);[rewrite Z.land_spec,X|];auto. }
 unfold WbRobPending.residual in Q. rewrite I in Q. exact Q.
Qed.
Lemma stable start env s k t n b :
 DutTrace.legal start env s k -> (n<128)%nat -> (t<=k)%nat -> unallocated s t k n ->
 Z.testbit (RobIndex.phy_pending (fst(s t)) n) b=false ->
 Z.testbit (RobIndex.phy_pending (fst(s k)) n) b=false.
Proof.
 intros L N K U V. induction K as [|a K IHK];[exact V|].
 apply (step _ _ _ _ _ _ L N (U a ltac:(lia))).
 apply IHK;[exact (DutEdge.previous _ _ _ _ L)|intros p T;apply U;lia].
Qed.
Lemma finished start env s k t n :
 DutTrace.legal start env s k -> (n<128)%nat -> (t<=k)%nat -> unallocated s t k n ->
 RobIndex.phy_pending (fst(s t)) n=1 -> WbRobEdge.ready (fst(s k)) n ->
 RobIndex.phy_pending (fst(s k)) n=0.
Proof.
 intros L N K U V R. apply Z.bits_inj. intro b. rewrite Z.bits_0.
 destruct (Z.eq_dec b 0) as [->|B];[exact R|].
 apply (stable _ _ _ _ _ _ _ L N K U). rewrite V. destruct b; [contradiction|destruct p; reflexivity|reflexivity].
Qed.
End CsrPathPendingBit.
