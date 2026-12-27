From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStq.
Import Stq.

From Huma Require Import HumaDutStqUpdate HumaDutStqWrite.
Import StqUpdate StqWrite.
From Huma Require Import HumaDutStqStaTrRows.
Import StqStaTrRows LoadLogic.
From Huma Require Import HumaDutWbRobMask HumaDutStqFastTypeQBPayloadPins HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQBPayloadFault HumaDutStqStaTrMux.
Module StqFastTypeQBSingleMiss.
Import StqFastTypeQPendingCheck StqFastTypeQBPayloadPins StqFastTypeQBPayloadFault.
Local Opaque all tab route_list port_at gates line.
Definition allow v p := VExprBinOp VBinLAnd (ref v) (slice p 35 33 1).
Definition gate q:=allow (v2 (gates q)) (response_payload (port_at q)).
Definition f:=WbRobMask.cache [809]%nat.
Definition check q:=row_b f (top (line q)) 1 (gate q).
Lemma cert : forallb (fun n=>check (Z.of_nat n)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pin q : 0<=q<64 -> drives (top (line q)) 1 (gate q).
Proof.
 intro Q. assert (A:In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
 pose proof (proj1 (forallb_forall _ _) cert _ A) as Y.
 change (check (Z.of_nat (Z.to_nat q))=true) in Y. rewrite Z2Nat.id in Y by lia.
 unfold drives. rewrite <- (WbRobMask.cache_ok [809]%nat).
 exact (row_sound _ _ _ _ Y).
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma enabled v p k (a:bool) :
  drives k 1 (allow v p) -> at_pin p 35 -> G 1 (ref v) (Z.b2z a) ->
  flag_of st k = (a && (grab st p 33 1 =? 1)).
Proof.
  intros K P [_ E].
  destruct (fragment _ _ H p 35 33 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) P) as [W V].
  assert (M : grab st p 33 1 = Z.b2z (grab st p 33 1 =? 1)).
  { change (0<=grab st p 33 1<2) in W. destruct (grab st p 33 1 =? 1) eqn:B.
    - apply Z.eqb_eq in B. exact B.
    - apply Z.eqb_neq in B. change (grab st p 33 1 = 0). lia. }
  rewrite M in V.
  assert (T:rd d st (id k) = value 1 (Z.b2z (a && (grab st p 33 1 =? 1)))).
  { apply (compute _ _ H _ _ _ _ _ _ K).
    unfold ev,allow,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E,V.
    rewrite E,V. destruct a,(grab st p 33 1 =? 1);reflexivity. }
  unfold flag_of,flag. rewrite (result _ _ H _ _ _ _ K T).
  destruct (a && (grab st p 33 1 =? 1));reflexivity.
Qed.

Lemma either q : 0<=q<64 -> miss st q=true \/ reply st q=true ->
 StqStaTrMux.pick st q<>None.
Proof.
 intro Q. set (u:=port_at q). set (t:=gates q).
  destruct (StqStaTrRows.valid _ Q) as (X & Y & Z & K & L & V & P & M & N & R).
  fold t u in X,Y,Z,K,L,V,P,M,N,R.
  pose proof (StqWrite.flagbit _ _ H _ X) as A.
  pose proof (StqWrite.flagbit _ _ H _ Y) as B.
  pose proof (StqWrite.flagbit _ _ H _ Z) as C.
  assert (O1:G 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  assert (T:G 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ K ltac:(lia) A T O1) as V0.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ L ltac:(lia) B T V0) as V1.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ V ltac:(lia) C T V1) as V2.
  destruct (StqUpdate.valid _ Q) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P35 & _).
  assert (J:G 1 (ref (v2 t)) (Z.b2z (flag_of st (h2 t) || flag_of st (h1 t) || flag_of st (h0 t)))).
  { destruct (flag_of st (h2 t)),(flag_of st (h1 t)),(flag_of st (h0 t));exact V2. }

 unfold miss,reply,StqStaTrMux.pick. fold u t.
 rewrite (StqStaTrMux.enabled _ _ H _ _ _ _ R P35 J),(enabled _ _ _ _ (pin _ Q) P35 J).
 destruct (flag_of st (h2 t)),(flag_of st (h1 t)),(flag_of st (h0 t));try discriminate.
 intros [E|E];discriminate.
Qed.
End Run.
End StqFastTypeQBSingleMiss.
