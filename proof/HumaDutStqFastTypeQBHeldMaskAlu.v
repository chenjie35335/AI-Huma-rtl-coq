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
From Huma Require Import HumaDutReadZero HumaDutEdge.
Import Bus ReadZero.
From Huma Require Import HumaDutPrfEdge.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutGprIqLayout.

From Huma Require Import HumaDutCsrPathRowIssue.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutStqFastTypeQBHeldBefore HumaDutNpcDeepMaskBase
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited.

From Huma Require Import HumaDutStqFastTypeQBClear.

From Huma Require Import HumaDutStqFastTypeQBHeldMaskRead HumaDutStqFastTypeQBHeldMaskEdge
 HumaDutStqFastTypeQBHeldMaskGate.
Module StqFastTypeQBHeldMaskAlu.
Import CsrPathRowIssue WbRobRetained StqFastTypeQBHeldMaskGate.
Lemma retained init env s k q n u p a f t x m b h :
 DutTrace.legal init env s q -> (k<q)%nat -> wired u p a f t x m b ->
 StqFastTypeQBHeldRelay.prior s (S q) n u k ->
 0<=h<32 ->
 Z.testbit (StqWrite.cut (word (fst(s k)) (GprIqLayout.arg u)) 38 32) h=true ->
 (forall v,(k<=v<q)%nat -> StqFastTypeQBClear.cleared (fst(s v)) h=false) ->
 Z.testbit (word (fst(s q)) (id x)) h=true.
Proof.
 intros L K (_&_&F&_&D&Q&E&_) (_&_&_&G&R&Y) H A C.
 induction q as [|q IH];[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as Lq.
 pose proof (StqFastTypeQBHeldBefore.power _ _ _ _ Lq (Y q ltac:(lia))) as P.
 pose proof (PrfEdge.running _ _ _ _ L (NpcDeepLifeWait.power _ _ _ _ Lq P)) as T.
 rewrite (StqFastTypeQBHeldMaskEdge.latched _ _ _ _ _ _ T D Q _ _ _ E H),F,(C q ltac:(lia)).
 destruct (Nat.eq_dec q k) as [->|Z].
 - rewrite G,A. reflexivity.
 - rewrite (proj1 (R q ltac:(lia))), (IH Lq ltac:(lia) ltac:(intros;apply R;lia)
    ltac:(intros;apply Y;lia) ltac:(intros;apply C;lia)). reflexivity.
Qed.
Theorem survives init env s j n u k q :
 DutTrace.legal init env s j -> (n<128)%nat -> (u<6)%nat ->
 StqFastTypeQBHeldRelay.prior s j n u k -> fresh s k u ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 (k<q<j)%nat -> unallocated s k q n -> NpcDeepLifeWait.survives (fst(s q)) n.
Proof.
 intros L N U T Fr B P Q Un.
 destruct (StqFastTypeQBHeldMaskGate.all u U) as (p&a&f&t&x&m&b&W).
 pose proof W as [Setup [Hold [F [X [_ [_ [_ Gate]]]]]]].
 pose proof T as [K [E [Z [Y [R Run]]]]].
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as Lq.
 destruct (Frame.at_edge _ _ _ _ Lq) as [d H].
 pose proof (StqFastTypeQBHeldBefore.power _ _ _ _ Lq (Run q ltac:(lia))) as Pow.
 pose proof (NpcDeepLifeWait.power _ _ _ _ Lq Pow) as Reset.
 apply (NpcDeepMaskBase.retain d (fst(s q)) n (word (fst(s q)) (id x)) H).
 - intros V y G. destruct (StqFastTypeQBHeldMaskRead.receive init env s k q n u (word (fst(s q)) 236989)
    (prefix _ _ _ _ (S q) L ltac:(lia)) ltac:(lia) N U E Z Fr Un
    ltac:(intros r i h;apply B;lia) ltac:(intros r h;apply P;lia)
    Reset V eq_refl y G) as [I J].
   pose proof (proj1 (PhysicalPc.get d (fst(s q)) H 236989 5 849 1017 ltac:(vm_compute;auto))) as Bound.
   refine (retained init env s k q n u p a f t x m b _ Lq (proj1 Q) W _ Bound I J).
   split;[lia|]. split;[exact E|]. split;[exact Z|]. split;[exact Y|].
   split;intros;[apply R|apply Run];lia.
 - apply (intact _ _ _ _ _ _ H Setup Hold Gate). rewrite X. exact (proj2 (R q Q)).
Qed.
End StqFastTypeQBHeldMaskAlu.
