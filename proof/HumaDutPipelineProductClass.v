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
From Huma Require Import HumaDutStqFastTypeQBHeldSelectAlu HumaDutCsrNormalIssue.
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutStqWrite
 HumaDutGprIqLayout HumaDutNpcDeepLdIqTicket HumaDutNpcDeepLdIqLong HumaDutStqFastTypeQBHeldSlow.
Module PipelineProductClass.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Import StqFastTypeQBHeldClass StqFastTypeQBHeldDecode ExAluEnable.

Lemma distinct p t k n m :
 wired p -> drives t 1 (VExprBinOp VBinShr (RV.lit 32 n)
  (VExprBinOp VBinMul (tap_expr 5 (typ p)) (RV.lit 32 1))) ->
 drives k 1 (la (op (issue p)) (op t)) -> flag st (id k)=true ->
 0<=n<2^32 -> which st p=m -> lane_bit n m=0 -> False.
Proof.
 intros (J&E&_) A B T N X Y.
 assert (W:rd d st (id t)=value 1 (lane_bit n (which st p))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   exact (shift d st (RV.lit 32 n) _ n _ ltac:(split;[exact N|reflexivity])
     (good_tap _ _ H 5 _ ltac:(lia) J)). }
 rewrite X,Y in W. pose proof (tap_bit _ _ H _ _ _ E) as R.
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ false B R W)),andb_false_r in T. discriminate.
Qed.
Lemma fast u b: (u<6)%nat -> flag st (StqFastTypeQBHeldSelectAlu.fire u)=true ->
 StqWrite.cut (word st (GprIqLayout.arg u)) 0 5=(if b:bool then 15 else 14) -> False.
Proof.
 intros U F X. destruct u as [|[|[|[|[|[|u]]]]]];try lia.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch0.connection F))) as K.
   change (which st ExAluDispatch0.port=(if b then 15 else 14)) in X. rewrite X in K. destruct b;discriminate.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch1.connection F))) as K.
   change (which st ExAluDispatch1.port=(if b then 15 else 14)) in X. rewrite X in K. destruct b;discriminate.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch2.connection F))) as K.
   change (which st ExAluDispatch2.port=(if b then 15 else 14)) in X. rewrite X in K. destruct b;discriminate.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch3.connection F))) as K.
   change (which st ExAluDispatch3.port=(if b then 15 else 14)) in X. rewrite X in K. destruct b;discriminate.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch4.connection F))) as K.
   change (which st ExAluDispatch4.port=(if b then 15 else 14)) in X. rewrite X in K. destruct b;discriminate.
 - pose proof (proj2 (proj2 (alu _ _ H _ ExAluDispatch5.connection F))) as K.
   change (which st ExAluDispatch5.port=(if b then 15 else 14)) in X. rewrite X in K. destruct b;discriminate.
Qed.
End Circuit.
Theorem mul (s:nat->IFF) p n u q d : observed d (fst(s q)) -> (u<6)%nat ->
 StqWrite.cut (word (fst(s q)) (GprIqLayout.arg u)) 0 5=14 ->
 NpcDeepLdIqTicket.circuit s p n u q ->
 (u=O \/ u=2%nat) /\ StqFastTypeQBHeldSlow.slow (fst(s p)) u /\ NpcDeepLdIqLong.chrono s p u q.
Proof.
 intros H U X [[_ (_&_&_&F&_)]|[[S C]|[-> [_ [L _]]]]].
 - contradiction (fast _ _ H _ false U F X).
 - split;[|exact (conj S C)]. pose proof (proj1 C) as F. destruct u as [|[|[|[|u]]]];[now left| |now right| |contradiction].
   + exfalso. exact (distinct _ _ H ExAluDispatch1.port (ReadZero.L 52791 419 716) (ReadZero.L 52792 509 756) 32768 14 ExAluDispatch1.connection
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F ltac:(lia) X eq_refl).
   + exfalso. exact (distinct _ _ H ExAluDispatch3.port (ReadZero.L 52863 456 354) (ReadZero.L 52864 510 78) 32768 14 ExAluDispatch3.connection
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F ltac:(lia) X eq_refl).
 - rewrite (CsrNormalIssue.accepted _ _ H) in L. unfold CsrNormalIssue.handshake in L. rewrite andb_true_iff,Z.eqb_eq in L.
   destruct L as [_ L]. change (StqWrite.cut (word (fst(s q)) (GprIqLayout.arg O)) 0 5=6) in L. congruence.
Qed.
End PipelineProductClass.
