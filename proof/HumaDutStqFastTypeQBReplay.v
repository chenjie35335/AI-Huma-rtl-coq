From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutInput.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutStq.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutStqUpdate.
Import Stq StqWrite.

From Huma Require Import HumaDutStqArray.

From Huma Require Import HumaDutStqArray.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqFastTypeQBPayloadValid.

From Huma Require Import HumaDutStqStaDeferred HumaDutStqStaRequest HumaDutStqArray.
Module StqFastTypeQBReplay.

Import StqStaDeferred StqStaRequest StqFastTypeQBPayloadValid.
Local Opaque StqUpdate.port_at StqUpdate.all StqArray.array.
Definition in_range a := a=a0 \/ a=a1 \/ a=a2.
Lemma old start env snapshots j :
 DutTrace.legal start env snapshots j ->
 let st:=fst (snapshots j) in
 (grab st lower 165 1 =? 1) = available st (index st) 21.
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  assert (R:routed d st).
  { intros k p n T. unfold input_at in T.
    destruct (row_at inputs p n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=k) in T. subst k.
    destruct (B _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (A _ _ _ E) X). }
  destruct (read _ _ H R) as [Q V]. fold st in Q,V.
  unfold grab. cbn [id lower]. rewrite V.

  assert (G:forallb (fun n=>StqArray.field_at (Z.of_nat n) 165 21 1) (seq 0 64)=true) by (vm_compute;reflexivity).
  pose proof (proj1 (forallb_forall _ _) G (Z.to_nat (index st))
     (proj2 (in_seq 64 0 (Z.to_nat (index st))) ltac:(lia))) as X.
  cbv beta in X. rewrite Z2Nat.id in X by lia.
  unfold available. f_equal. exact (StqArray.field_value st _ 165 21 1 1 Q X ltac:(lia) ltac:(lia)).
Qed.
Lemma down d st p a b :
 observed d st -> drives p 1 (VExprBinOp VBinLAnd (ref a) (ref b)) -> at_pin a 1 -> at_pin b 1 ->
 flag_of st p=true -> flag_of st a=true /\ flag_of st b=true.
Proof.
 intros H D A B V.
 pose proof (ReadRoute.bit_value _ _ _ _ (Stq.conjunction _ _ H _ _ _ _ _ D
    (flagbit _ _ H _ A) (flagbit _ _ H _ B))) as W.
 rewrite <- andb_true_iff,<- W. exact V.
Qed.
Definition allow := Pin 96038 505 479.
Definition live := Pin 95845 122 149.
Definition ok := Pin 95842 119 173.
Definition ready := Pin 95840 115 1.
Definition in_window := Pin 95839 109 664.
Definition cert x y z := drives x 1 (VExprBinOp VBinLAnd (ref y) (ref z)) /\ at_pin y 1 /\ at_pin z 1.
Lemma pins :
 cert (defer a0) allow (Pin 96025 503 763) /\ cert (defer a1) allow (Pin 96032 503 764) /\
 cert (defer a2) allow (Pin 96039 503 765) /\ cert allow (Pin 96020 504 513) live /\
 cert live ok (Pin 95844 109 531) /\ cert ok ready (Pin 95841 109 530) /\
 drives ready 1 (VExprBinOp VBinLAnd (ref in_window) (StqUpdate.slice lower 166 165 1)) /\
 at_pin in_window 1 /\ at_pin lower 166.
Proof. vm_compute. repeat constructor. Qed.
Theorem accepted start env s j a :
 DutTrace.legal start env s j -> in_range a ->
 let st:=fst (s j) in flag_of st (defer a)=true -> available st (index st) 21=true.
Proof.
 intros L A st C. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct pins as (A0&A1&A2&B&D&E&Y&P&F).
 assert (N:forall x y z,cert x y z -> flag_of st x=true -> flag_of st y=true /\ flag_of st z=true)
 by (intros x y z [T [X Z]];exact (down _ _ _ _ _ H T X Z)).
 assert (M:flag_of st allow=true).
 { destruct A as [-> | [-> | -> ]]; [exact (proj1 (N _ _ _ A0 C))|exact (proj1 (N _ _ _ A1 C))|exact (proj1 (N _ _ _ A2 C))]. }
 pose proof (proj1 (N _ _ _ E (proj1 (N _ _ _ D (proj2 (N _ _ _ B M)))))) as K.
 pose proof (StqWrite.fragment _ _ H lower 166 165 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as [W V].
 change (0<=grab st lower 165 1<2) in W.
 pose proof (old _ _ _ _ L) as HH. change ((grab st lower 165 1 =? 1)=available st (index st) 21) in HH. rewrite <- HH.
 destruct (grab st lower 165 1 =? 1) eqn:U;[reflexivity|]. apply Z.eqb_neq in U.
 assert (Z:grab st lower 165 1=0) by lia. rewrite Z in V.
 assert (T:rd d st (id ready)=value 1 0).
 { apply (compute _ _ H _ _ _ _ _ _ Y).
   pose proof (flagbit _ _ H in_window P) as J. change (ev d st (ref in_window)=value 1 (Z.b2z (flag_of st in_window))) in J.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in J,V. rewrite J,V.
   destruct (flag_of st in_window);reflexivity. }
 unfold flag_of,flag in K. rewrite (result _ _ H _ _ _ _ Y T) in K. discriminate.
Qed.
End StqFastTypeQBReplay.
