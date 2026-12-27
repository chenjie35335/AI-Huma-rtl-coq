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
From Huma Require Import HumaDutGuard HumaDutStqRead HumaDutMemReadyStore HumaDutSelect HumaDutPack.
Module NpcDeepStaTlbGuard.
Import StqFastTypeQBReplay.
Import StqStaDeferred StqStaRequest StqFastTypeQBPayloadValid.
Local Opaque StqUpdate.port_at StqUpdate.all StqArray.array.
Lemma old start env snapshots j :
 DutTrace.legal start env snapshots j ->
 let st:=fst (snapshots j) in
 (grab st lower 162 1 =? 1) = available st (index st) 13.
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  assert (R:routed d st).
  { intros k p n T. unfold input_at in T.
    destruct (row_at inputs p n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=k) in T. subst k.
    destruct (B _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (A _ _ _ E) X). }
  destruct (read _ _ H R) as [Q V]. fold st in Q,V.
  unfold grab. cbn [id lower]. rewrite V.

  assert (G:forallb (fun n=>StqArray.field_at (Z.of_nat n) 162 13 1) (seq 0 64)=true) by (vm_compute;reflexivity).
  pose proof (proj1 (forallb_forall _ _) G (Z.to_nat (index st))
     (proj2 (in_seq 64 0 (Z.to_nat (index st))) ltac:(lia))) as X.
  cbv beta in X. rewrite Z2Nat.id in X by lia.
  unfold available. f_equal. exact (StqArray.field_value st _ 162 13 1 1 Q X ltac:(lia) ltac:(lia)).
Qed.
Definition no_pf:=Pin 95844 109 531.
Lemma driver: drives no_pf 1 (VExprUniOp VUniNot (StqUpdate.slice lower 166 162 1)).
Proof. vm_compute;reflexivity. Qed.
Definition vector:=VExprBinOp VBinShr (tap_expr 64 MemReadyStore.vec)
  (VExprBinOp VBinMul (node 247232) (RV.num 1)).
Lemma routed_bit d st: observed d st -> flag_of st in_window=MemReadyStore.live st (index st).
Proof.
 intro H.
 assert (D:drives in_window 1 vector) by (vm_compute;reflexivity).
 apply (ReadRoute.bit_value d st).
 destruct (good_tap _ _ H 64 MemReadyStore.vec ltac:(lia) ltac:(split;[vm_compute;auto|cbn;lia])) as [_ A].
 destruct (full _ _ H (StqRead.rob StqStaDeferred.route) 6 ltac:(lia) (proj1 StqStaDeferred.routes)) as [Q L].
 change (0<=index st<2^6) in Q. change (ev d st (node 247232)=value 6 (index st)) in L.
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast,vector in *. cbn [evalExpr sfbits]. rewrite A,L.
 set (q:=index st) in *.
 change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (pick st 64 MemReadyStore.vec mod 2^64)
   (((q mod 2^6)*1) mod 2^32) mod 2^1) 1 false) (Build_SZ (2^1-1) 1 false))) = value 1 (Z.b2z (MemReadyStore.live st q))).
 rewrite (Z.mod_small q _ Q),Z.mul_1_r,(Z.mod_small q (2^32) ltac:(lia)).
 unfold MemReadyStore.live. set (x:=Z.shiftr _ q mod 2^1).
 assert (0<=x<2) by (unfold x;apply Z.mod_pos_bound;lia).
 assert (x=0 \/ x=1) as [-> | ->] by lia;reflexivity.
Qed.
Theorem accepted start env s j a :
 DutTrace.legal start env s j -> in_range a ->
 let st:=fst (s j) in flag_of st (defer a)=true -> MemReadyStore.live st (index st)=true /\ available st (index st) 13=false.
Proof.
 intros L A st C. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct pins as (A0&A1&A2&B&D&E&Y&P&F).
 assert (N:forall x y z,StqFastTypeQBReplay.cert x y z -> flag_of st x=true -> flag_of st y=true /\ flag_of st z=true)
 by (intros x y z [T [X Z]];exact (down _ _ _ _ _ H T X Z)).
 assert (M:flag_of st allow=true).
 { destruct A as [-> | [-> | -> ]]; [exact (proj1 (N _ _ _ A0 C))|exact (proj1 (N _ _ _ A1 C))|exact (proj1 (N _ _ _ A2 C))]. }
 destruct (N _ _ _ D (proj2 (N _ _ _ B M))) as [J K].
 split.
 - rewrite <- (routed_bit _ _ H). pose proof (proj1 (N _ _ _ E J)) as U.
   pose proof (StqWrite.fragment _ _ H lower 166 165 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as [W V].
   change (0<=grab st lower 165 1<2) in W.
   assert (R:rd d st (id ready)=value 1 (Z.b2z (flag_of st in_window && (grab st lower 165 1=?1)))).
   { apply (compute _ _ H _ _ _ _ _ _ Y).
     pose proof (flagbit _ _ H in_window P) as G. change (ev d st (ref in_window)=value 1 (Z.b2z (flag_of st in_window))) in G.
     unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in G,V. rewrite G,V.
     assert (grab st lower 165 1=0 \/ grab st lower 165 1=1) as [->| ->] by lia;destruct (flag_of st in_window);reflexivity. }
   exact (proj1 (andb_prop _ _ (eq_trans (eq_sym (ReadRoute.bit_value _ _ _ _ R)) U))).
 - 
 pose proof (StqWrite.fragment _ _ H lower 166 162 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as [W V].
 change (flag_of st no_pf=true) in K. pose proof (old _ _ _ _ L) as HH. fold st in HH. rewrite <- HH.
 destruct (grab st lower 162 1 =? 1) eqn:U;[|reflexivity]. apply Z.eqb_eq in U.
 rewrite U in V.
 assert (T:rd d st (id no_pf)=value 1 0).
 { apply (compute _ _ H _ _ _ _ _ _ driver).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V. reflexivity. }
 unfold flag_of,flag in K. rewrite (result _ _ H _ _ _ _ driver T) in K. discriminate.
Qed.
End NpcDeepStaTlbGuard.
