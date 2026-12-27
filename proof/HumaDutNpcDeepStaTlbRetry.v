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
From Huma Require Import HumaDutStqFastTypeQBReplay HumaDutStqFastTypeQBPayloadFault.
Module NpcDeepStaTlbRetry.
Import StqFastTypeQBReplay.
Import StqStaDeferred StqStaRequest StqFastTypeQBPayloadValid.
Local Opaque StqUpdate.port_at StqUpdate.all StqArray.array.
Lemma old start env snapshots j :
 DutTrace.legal start env snapshots j ->
 let st:=fst (snapshots j) in
 (grab st lower 164 1 =? 1) = available st (index st) 11.
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  assert (R:routed d st).
  { intros k p n T. unfold input_at in T.
    destruct (row_at inputs p n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=k) in T. subst k.
    destruct (B _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (A _ _ _ E) X). }
  destruct (read _ _ H R) as [Q V]. fold st in Q,V.
  unfold grab. cbn [id lower]. rewrite V.

  assert (G:forallb (fun n=>StqArray.field_at (Z.of_nat n) 164 11 1) (seq 0 64)=true) by (vm_compute;reflexivity).
  pose proof (proj1 (forallb_forall _ _) G (Z.to_nat (index st))
     (proj2 (in_seq 64 0 (Z.to_nat (index st))) ltac:(lia))) as X.
  cbv beta in X. rewrite Z2Nat.id in X by lia.
  unfold available. f_equal. exact (StqArray.field_value st _ 164 11 1 1 Q X ltac:(lia) ltac:(lia)).
Qed.
Definition no_pa:=Pin 95841 109 530.
Lemma driver: drives no_pa 1 (VExprUniOp VUniNot (StqUpdate.slice lower 166 164 1)).
Proof. vm_compute;reflexivity. Qed.
Theorem accepted start env s j a :
 DutTrace.legal start env s j -> in_range a ->
 let st:=fst (s j) in flag_of st (defer a)=true -> available st (index st) 11=false.
Proof.
 intros L A st C. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct pins as (A0&A1&A2&B&D&E&Y&P&F).
 assert (N:forall x y z,StqFastTypeQBReplay.cert x y z -> flag_of st x=true -> flag_of st y=true /\ flag_of st z=true)
 by (intros x y z [T [X Z]];exact (down _ _ _ _ _ H T X Z)).
 assert (M:flag_of st allow=true).
 { destruct A as [-> | [-> | -> ]]; [exact (proj1 (N _ _ _ A0 C))|exact (proj1 (N _ _ _ A1 C))|exact (proj1 (N _ _ _ A2 C))]. }
 pose proof (proj2 (N _ _ _ E (proj1 (N _ _ _ D (proj2 (N _ _ _ B M)))))) as K.
 pose proof (StqWrite.fragment _ _ H lower 166 164 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as [W V].
 change (flag_of st no_pa=true) in K. pose proof (old _ _ _ _ L) as HH. fold st in HH. rewrite <- HH.
 destruct (grab st lower 164 1 =? 1) eqn:U;[|reflexivity]. apply Z.eqb_eq in U.
 rewrite U in V.
 assert (T:rd d st (id no_pa)=value 1 0).
 { apply (compute _ _ H _ _ _ _ _ _ driver).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V. reflexivity. }
 unfold flag_of,flag in K. rewrite (result _ _ H _ _ _ _ driver T) in K. discriminate.
Qed.
End NpcDeepStaTlbRetry.
