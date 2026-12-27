From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import Bus LoadLogic.
From Huma Require Import HumaDutPrfEdge.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutGprIqLayout.

From Huma Require Import HumaDutCsrPathRowIssue.
From Huma Require Import HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutStqFastTypeQBHeldBefore HumaDutNpcDeepMaskBase
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited.

From Huma Require Import HumaDutStqFastTypeQBClear.

From Huma Require Import HumaDutStqFastTypeQBHeldMaskRead HumaDutStqFastTypeQBHeldMaskEdge.

From Huma Require Import HumaDutStqFastTypeQBHeldMaskPort HumaDutStqFastTypeQBHeldLong.
Module StqFastTypeQBHeldMaskSlow.
Import CsrPathRowIssue WbRobRetained StqFastTypeQBHeldMaskPort StqFastTypeQBHeldLong.
Lemma retained init env s k q n u j z h :
 DutTrace.legal init env s j -> (k<z<=q /\ q<j)%nat -> (u<4)%nat ->
 start s j n u k -> stage s u k q -> 0<=h<32 ->
 Z.testbit (StqWrite.cut (word (fst(s k)) (GprIqLayout.arg u)) 38 32) h=true ->
 (forall v,(k<=v<z)%nat -> StqFastTypeQBClear.cleared (fst(s v)) h=false) ->
 Z.testbit (word (fst(s z)) (deps u)) h=true.
Proof.
 intros L K U (_&_&_&Y) (G&R&_) H A C.
 destruct (all _ U) as (p&a&f&t&x&m&b&_&_&F&_&_&X&D&Q&E&_).
 rewrite <- X. induction z as [|z IH];[lia|].
 pose proof (prefix _ _ _ _ (S z) L ltac:(lia)) as M.
 pose proof (DutEdge.previous _ _ _ _ M) as Lq.
 pose proof (StqFastTypeQBHeldBefore.power _ _ _ _ Lq (Y z ltac:(lia))) as P.
 pose proof (PrfEdge.running _ _ _ _ M (NpcDeepLifeWait.power _ _ _ _ Lq P)) as T.
 rewrite (StqFastTypeQBHeldMaskEdge.latched _ _ _ _ _ _ T D Q _ _ _ E H),F,(C z ltac:(lia)).
 destruct (Nat.eq_dec z k) as [->|Z].
 - rewrite G,A. reflexivity.
 - rewrite (proj1 (R z ltac:(lia))), (IH ltac:(lia) ltac:(intros;apply C;lia)). reflexivity.
Qed.
Lemma marked init env s j n u k q p z :
 DutTrace.legal init env s j -> (n<128)%nat -> (u<4)%nat ->
 start s j n u k -> fresh s k u ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 stage s u k q -> (k<q<j)%nat -> (k<z<=q /\ z<=p<j)%nat -> unallocated s k p n ->
 flag (fst(s p)) 57664=true -> forall x,NpcDeepMaskBase.younger (fst(s p)) n x ->
 Z.testbit (word (fst(s z)) (deps u)) (NpcDeepMaskBase.label (fst(s p)))=true /\
 forall v,(z<=v<p)%nat -> StqFastTypeQBClear.cleared (fst(s v)) (NpcDeepMaskBase.label (fst(s p)))=false.
Proof.
 intros L N U T Fr B P Stage Q S0 Un V y G.
 pose proof T as [K [E [Z Run]]].
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as Lq.
 destruct (Frame.at_edge _ _ _ _ Lq) as [d H].
 pose proof (StqFastTypeQBHeldBefore.power _ _ _ _ Lq (Run p ltac:(lia))) as Pow.
 pose proof (NpcDeepLifeWait.power _ _ _ _ Lq Pow) as Reset.
 destruct (StqFastTypeQBHeldMaskRead.receive init env s k p n u (word (fst(s p)) 236989)
    (prefix _ _ _ _ (S p) L ltac:(lia)) ltac:(lia) N ltac:(lia) E Z Fr Un
    ltac:(intros r i h;apply B;lia) ltac:(intros r h;apply P;lia)
    Reset V eq_refl y G) as [I J].
 pose proof (proj1 (PhysicalPc.get d (fst(s p)) H 236989 5 849 1017 ltac:(vm_compute;auto))) as Bound.
 split;[|intros;apply J;lia].
 exact (retained init env s k q n u j z _ L ltac:(lia) U T Stage Bound I ltac:(intros;apply J;lia)).
Qed.
Theorem safe init env s j n u k q p :
 DutTrace.legal init env s j -> (n<128)%nat -> (u<4)%nat ->
 start s j n u k -> fresh s k u ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 stage s u k q -> (k<q<j)%nat -> (k<p<=q)%nat -> unallocated s k p n ->
 flag (fst(s p)) 89879=false /\ NpcDeepLifeWait.survives (fst(s p)) n.
Proof.
 intros L N U T Fr B P Stage Q S0 Un.
 destruct (all _ U) as (r&a&f&t&x&m&b&W).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d H].
 assert (E:flag (fst(s p)) (held u)=true \/ flag (fst(s p)) (enable u)=true).
 { destruct (Nat.eq_dec p q) as [->|V].
   - right;exact (proj2 (proj2 Stage)).
   - left;exact (proj2 (proj1 (proj2 Stage) p ltac:(lia))). }
 destruct (normal _ _ _ _ _ _ _ _ _ _ H W E) as [C D].
 split;[exact C|]. refine (NpcDeepMaskBase.retain _ _ n _ H _ D).
 intros V y G. exact (proj1 (marked init env s j n u k q p p L N U T Fr B P Stage Q ltac:(lia) Un V y G)).
Qed.
Theorem read init env s j n u k q p :
 DutTrace.legal init env s j -> (n<128)%nat -> (u<4)%nat ->
 start s j n u k -> fresh s k u ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 stage s u k q -> (k<q<j)%nat -> (q<p<j)%nat -> unallocated s k p n ->
 flag (fst(s p)) 57664=true -> forall x,NpcDeepMaskBase.younger (fst(s p)) n x ->
 Z.testbit (word (fst(s q)) (deps u)) (NpcDeepMaskBase.label (fst(s p)))=true /\
 forall v,(q<=v<p)%nat -> StqFastTypeQBClear.cleared (fst(s v)) (NpcDeepMaskBase.label (fst(s p)))=false.
Proof. intros L N U T Fr B P Stage Q S0 Un. exact (marked init env s j n u k q p q L N U T Fr B P Stage Q ltac:(lia) Un). Qed.
End StqFastTypeQBHeldMaskSlow.
