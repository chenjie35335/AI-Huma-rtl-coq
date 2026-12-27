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
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutMatchDiagTrace
  HumaDutStqWrite HumaDutRobFlags.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice.
From Huma Require Import HumaDutPtwNextDSolve.
From Huma Require Import HumaDutPtwNextDChain HumaDutPtwNext HumaDutPtwNextDirect
 HumaDutPtwNextDport HumaDutPtwNextDArray.
Module PtwDFlow.
Import PtwDPaths PtwDChoice PtwDSolve PtwDChain.
Lemma low st k : sense st (k,0)=false -> flag st k=false.
Proof.
 intros S. unfold flag. apply Z.eqb_neq. intro A. change (Z.testbit (word st k) 0=false) in S.
 rewrite A in S. discriminate.
Qed.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma idle t x k b y :
 proper 1 t -> atwidth x 1 -> drives k 1 (VExprBinOp VBinLAnd (tap_expr 1 t) (op x)) ->
 atwidth b 1 -> drives y 1 (VExprBinOp VBinLOr (op k) (op b)) ->
 sense st (place t 0)=false -> sense st (id b,0)=false -> flag st (id y)=false.
Proof.
 intros T X K B Y E D. pose proof (ctrl _ _ H _ T) as A. rewrite E in A.
 pose proof (tap_bit _ _ H _ _ _ B) as C. rewrite (low _ _ D) in C.
 pose proof (PtwNext.land _ _ H _ _ _ _ _ _ _ K A (tap_bit _ _ H _ _ _ X)) as R.
 exact (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ Y R C)).
Qed.
Lemma zero k p n : located p n k 1 -> (flag st k=true -> flag st 271556=true) ->
 flag st 271556=false -> sense st (k,0)=false.
Proof.
 intros T A B. pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ T)) as V.
 change (0 <= word st k < 2) in V. unfold sense,flag in *. cbn [fst].
 assert (word st k=0 \/ word st k=1) as [X|X] by lia;rewrite X in *;[reflexivity|].
 specialize (A eq_refl). congruence.
Qed.
Lemma start90061 : flag st 271556=false -> sense st (90061,0)=false.
Proof.
 apply (zero 90061 130 1129 ltac:(vm_compute;auto)). intro A90061.
 pose proof (proj1 (PtwDirect.hit _ _ H 90061 130 1129 90060 90058 104 724 129 697 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A90061)) as A90060.
 pose proof (proj1 (PtwDirect.hit _ _ H 90060 104 724 90033 90059 94 951 11 220 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A90060)) as A90033.
 pose proof (proj1 (PtwDirect.hit _ _ H 90033 94 951 90031 90032 42 354 11 205 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A90033)) as A90031.
 pose proof (proj2 (PtwDirect.hit _ _ H 90031 42 354 90030 271556 11 204 874 304 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A90031)) as A271556.
 exact A271556.
Qed.
Lemma start90067 : flag st 271556=false -> sense st (90067,0)=false.
Proof.
 apply (zero 90067 309 72 ltac:(vm_compute;auto)). intro A90067.
 pose proof (proj1 (PtwDirect.hit _ _ H 90067 309 72 271556 90066 874 304 306 256 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A90067)) as A271556.
 exact A271556.
Qed.
Lemma no_response : flag st 271556=false ->
 empty st 284384 /\ Forall (fun c=>flag st (id (PtwDport.bypass c))=false) PtwDport.channels.
Proof.
 intro V. pose proof (start90061 V) as X0. pose proof (start90067 V) as Y0.
 pose proof verified as J.
 pose proof (Forall_inv J) as G0. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G0 X0 Y0) as [[X1 Y1] K0].
 pose proof (idle (Tap 90061 1 None 130 1129) (L 288716 568 581) (L 90501 571 0) (L 288480 641 675) (L 199988 642 896) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) X0 K0) as P0.
 pose proof (Forall_inv J) as G1. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G1 X1 Y1) as [[X2 Y2] K1].
 pose proof (idle (Tap 288483 122 (Some 61) 744 538) (L 287417 763 282) (L 91049 765 204) (L 287189 780 477) (L 25580 781 330) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) X1 K1) as P1.
 pose proof (Forall_inv J) as G2. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G2 X2 Y2) as [[X3 Y3] K2].
 pose proof (idle (Tap 287192 122 (Some 61) 783 32) (L 286866 784 268) (L 91595 786 9) (L 286632 787 36) (L 79914 787 57) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) X2 K2) as P2.
 pose proof (Forall_inv J) as G3. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G3 X3 Y3) as [[X4 Y4] K3].
 pose proof (idle (Tap 286634 122 (Some 61) 787 198) (L 286238 787 575) (L 92123 787 685) (L 286011 792 1036) (L 119979 793 582) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) X3 K3) as P3.
 pose proof (Forall_inv J) as G4. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G4 X4 Y4) as [[X5 Y5] K4].
 pose proof (idle (Tap 286013 122 (Some 61) 794 742) (L 285655 795 11) (L 92665 795 187) (L 285422 800 181) (L 162834 800 387) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) X4 K4) as P4.
 pose proof (Forall_inv J) as G5. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G5 X5 Y5) as [[X6 Y6] K5].
 pose proof (idle (Tap 285424 122 (Some 61) 801 383) (L 285123 802 45) (L 93206 802 352) (L 284897 804 383) (L 194908 804 430) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) X5 K5) as P5.
 pose proof (Forall_inv J) as G6. apply Forall_inv_tail in J.
 destruct (stage_ok _ _ _ H U G6 X6 Y6) as [[X7 Y7] K6].
 pose proof (idle (Tap 284900 122 (Some 61) 805 139) (L 284594 806 191) (L 93930 806 562) (L 284382 807 214) (L 204449 807 233) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) X6 K6) as P6.
 split;[exact (conj X7 Y7)|].
 apply Forall_cons;[exact P0|].
 apply Forall_cons;[exact P1|].
 apply Forall_cons;[exact P2|].
 apply Forall_cons;[exact P3|].
 apply Forall_cons;[exact P4|].
 apply Forall_cons;[exact P5|].
 apply Forall_cons;[exact P6|].
 constructor.
Qed.
End Run.
End PtwDFlow.
