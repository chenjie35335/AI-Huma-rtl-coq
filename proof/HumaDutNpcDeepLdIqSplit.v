From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExAluEnable.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2
 HumaDutExAluDispatch3 HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldDecode.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldSelectAlu HumaDutCsrNormalSlotMux HumaDutCsrNormalIssue.
Module NpcDeepLdIqSplit.

Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Import StqFastTypeQBHeldClass StqFastTypeQBHeldDecode ExAluEnable.
Lemma apart x : 0<=x<32 -> lane_bit 81794 x=1 -> lane_bit 32768 x=0.
Proof.
 intro B. assert (N:(Z.to_nat x<32)%nat) by lia. rewrite <- (Z2Nat.id x ltac:(lia)).
 generalize (Z.to_nat x) N. clear N. intros n Q.
 do 32 (destruct n as [|n];[vm_compute;intros;first [discriminate|reflexivity]|]).
 lia.
Qed.
Lemma distinct p t k :
 wired p -> drives t 1 (VExprBinOp VBinShr (RV.lit 32 32768)
  (VExprBinOp VBinMul (tap_expr 5 (typ p)) (RV.lit 32 1))) ->
 drives k 1 (la (op (issue p)) (op t)) -> flag st (id k)=true -> flag st (id (fire p))=false.
Proof.
 intros Q A B T. destruct (flag st (id (fire p))) eqn:F;[|reflexivity].
 destruct (alu d st H p Q F) as [I [L M]]. destruct Q as (J&E&_).
 assert (W:rd d st (id t)=value 1 (lane_bit 32768 (which st p))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   exact (shift d st (RV.lit 32 32768) _ 32768 _ ltac:(split;[lia|reflexivity])
     (good_tap _ _ H 5 _ ltac:(lia) J)). }
 rewrite (apart _ L M) in W. pose proof (tap_bit _ _ H _ _ _ E) as R. rewrite I in R.
 rewrite (ReadRoute.bit_value _ _ _ false (logical _ _ H _ _ _ true false B R W)) in T. discriminate.
Qed.

Definition slow_fire (u:nat):=nth u [52741;52792;52828;52864] 0.
Lemma single u: (u<4)%nat -> flag st (slow_fire u)=true ->
 flag st (StqFastTypeQBHeldSelectAlu.fire u)=false.
Proof.
 intros U F. destruct u as [|[|[|[|u]]]];try lia.
 - exact (StqFastTypeQBHeldFeedback.distinct d st H ExAluDispatch0.port (ReadZero.L 52740 402 350) (ReadZero.L 52741 509 439) ExAluDispatch0.connection
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F).
 - exact (distinct ExAluDispatch1.port (ReadZero.L 52791 419 716) (ReadZero.L 52792 509 756) ExAluDispatch1.connection
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F).
 - exact (StqFastTypeQBHeldFeedback.distinct d st H ExAluDispatch2.port (ReadZero.L 52827 442 289) (ReadZero.L 52828 509 1070) ExAluDispatch2.connection
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F).
 - exact (distinct ExAluDispatch3.port (ReadZero.L 52863 456 354) (ReadZero.L 52864 510 78) ExAluDispatch3.connection
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F).
Qed.
Lemma serial : CsrNormalSlotMux.load st=true -> flag st 52756=false.
Proof.
 rewrite (CsrNormalIssue.accepted _ _ H). unfold CsrNormalIssue.handshake. rewrite andb_true_iff,Z.eqb_eq. intros [_ A].
 destruct (flag st 52756) eqn:F;[|reflexivity].
 destruct (alu _ _ H _ ExAluDispatch0.connection F) as (_&_&K).
 change (which st ExAluDispatch0.port=6) in A. rewrite A in K. discriminate.
Qed.
End Circuit.
End NpcDeepLdIqSplit.
