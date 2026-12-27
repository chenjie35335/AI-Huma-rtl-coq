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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutNpcNextMux HumaDutIrqPolicy HumaDutIrqExact
 HumaDutCsrIrq HumaDutLdStep HumaDutRdStep HumaDutRedirect HumaDutDirectTrap
 HumaDutRedirectStep.
From Huma Require Import HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextStep.
From Huma Require Import HumaDutNpcNextControl HumaDutNpcNextBru HumaDutNpcNextCond HumaDutStq.
From Huma Require Import HumaDutNpcNextHistory HumaDutNpcNextRead HumaDutNpcNextTable
  HumaDutNpcNextPacket HumaDutNpcNextPort HumaDutNpcNextStage HumaDutNpcNextCapture
  HumaDutPrfEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcNextReplay HumaDutReadZero HumaDutWbRobRest HumaDutWbRobEdge
 HumaDutWbRobRetained HumaDutWbRobCapture HumaDutWbRobHistory HumaDutRobDoneProgress
 HumaDutSqNextReplay HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutRetire HumaDutInput.
From Huma Require Import HumaDutNpcNextExpect HumaDutWbRobMask HumaDutWbRobKeep
 HumaDutWbRobStep HumaDutWbRobPending HumaDutRobDoneIndex.
Module NpcNextCarry.
Import ReadZero WbRobMask WbRobStep WbRobRest NpcNextExpect.
Local Notation net := (row_at cells).
Definition other := [89699;89713;89727;89742;89798;89812;89826].
Definition keeps k := existsb (Z.eqb k) other.
Definition gates us := map (fun u => id (change_en u))
  (filter (fun u => negb (keeps (id (filter_bits u)))) us).
Definition silent st ks := Forall (fun k => flag st k = false) ks.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma mask k p n a :
 drives (L k p n) 3 (VExprUniOp VUniNeg (RV.resize 3 (RV.lit 3 a))) ->
 a=1 \/ a=4 -> group (word st k) = true.
Proof.
  intros D A. assert (R:rd d st k = value 3 (if a =? 1 then 6 else 3)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ D). destruct A as [->| ->];reflexivity. }
  change (rd d st (id (L k p n)) = value 3 (if a =? 1 then 6 else 3)) in R.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in R.
  cbn [id] in R. unfold word. rewrite R. destruct A as [->| ->];reflexivity.
Qed.
Lemma known k : keeps k = true -> group (word st k) = true.
Proof.
  unfold keeps,other. rewrite existsb_exists. intros [x [I E]].
  apply Z.eqb_eq in E. subst k.
  destruct I as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
  - exact (mask 89699 0 336 1 ltac:(vm_compute;reflexivity) (or_introl eq_refl)).
  - exact (mask 89713 0 337 1 ltac:(vm_compute;reflexivity) (or_introl eq_refl)).
  - exact (mask 89727 0 338 1 ltac:(vm_compute;reflexivity) (or_introl eq_refl)).
  - exact (mask 89742 0 339 1 ltac:(vm_compute;reflexivity) (or_introl eq_refl)).
  - exact (mask 89798 0 343 4 ltac:(vm_compute;reflexivity) (or_intror eq_refl)).
  - exact (mask 89812 0 344 4 ltac:(vm_compute;reflexivity) (or_intror eq_refl)).
  - exact (mask 89826 0 345 4 ltac:(vm_compute;reflexivity) (or_intror eq_refl)).
Qed.
Definition pending1 l := group (pending st (Next l)).
Lemma advance l u :
  WbRobRest.path net l u -> atwidth l 7 -> pending1 l = true ->
  (flag st (id (change_en u)) = true -> keeps (id (filter_bits u)) = true) ->
  atwidth (out (port u)) 7 /\ pending1 (out (port u)) = true.
Proof.
  intros (T & M & D & F & O) R Done K0.
  pose proof (width_of _ _ _ O) as U. split; [exact U|].
  destruct (joined _ _ H _ _ _ (WbRobKeep.mask_value _ _ H _ _ _ M R D) F) as [y [Y K]].
  pose proof (tap_bit d st H _ _ _ T) as B.
  destruct (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ O ltac:(lia) B Y
    (PhysicalPc.get _ _ H _ _ _ _ R)) as [_ V].
  change (rd d st (id (out (port u))) = value 7
    (if flag st (id (change_en u)) then y else word st (id l))) in V.
  rewrite (proj1 (typed d st H _ _ _ _ U)) in V.
  unfold pending1. cbn [pending]. unfold word at 1. rewrite V.
  destruct (flag st (id (change_en u)));[|exact Done].
  change (Z.testbit (bitSlice y 4 7) 1 = true). rewrite K,Z.land_spec.
  unfold pending1,group in Done. rewrite Done. exact (known _ (K0 eq_refl)).
Qed.
Lemma all_ports l us z :
  later net l us z -> atwidth l 7 -> pending1 l = true -> silent st (gates us) ->
  pending1 z = true.
Proof.
  revert l. induction us as [|u us IH];[intros l ->;auto|].
  intros l [P Q] R S M.
  unfold gates in M. cbn [filter] in M.
  destruct (keeps (id (filter_bits u))) eqn:F.
  - destruct (advance _ _ P R S (fun _=>F)) as [T U]. exact (IH _ Q T U M).
  - inversion M as [|x xs A B];subst.
    destruct (advance _ _ P R S ltac:(congruence)) as [T U]. exact (IH _ Q T U B).
Qed.
Lemma carry n : (n<128)%nat -> group (RobIndex.phy_pending st n) = true ->
  silent st (gates (suffix (WbRobEdge.entry n))) ->
  group (WbRobCapture.remaining st (WbRobEdge.entry n)) = true.
Proof.
  intros N G S.
  destruct (WbRobEdge.physical _ N) as (E & T & L & _).
  refine (all_ports _ _ _ L T _ S).
  unfold pending1. rewrite <- E.
  change (group (WbRobPending.residual st n) = true).
  rewrite (WbRobPending.exact_mask _ _ H _ N).
  destruct (WbRobPending.any_hit st n);[|exact G].
  unfold group. rewrite Z.land_spec. unfold group in G. rewrite G. reflexivity.
Qed.
End Run.
End NpcNextCarry.
