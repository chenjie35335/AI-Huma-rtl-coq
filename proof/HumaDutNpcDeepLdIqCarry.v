From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutStatusBits.
From Huma Require Import HumaDutExAluIssue HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask.
From Huma Require Import HumaDutExMulWinner HumaDutExMulCapture HumaDutCapture.
From Huma Require Import HumaDutStqFastTypeQBHeldSlice.

From Huma Require Import HumaDutGprLastPath.

From Huma Require Import HumaDutPipeline.
Module NpcDeepLdIqCarry.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits StqFastTypeQBHeldSlice.
Definition sample p k o w := Capture.ff w (direct k w) (ReadZero.t (load p) 257 o).
Definition tie t k o w := found t o w (id k) /\ (58<=o \/ (o=0 /\ w=5)).
Lemma latched st after p t f q :
 PrfEdge.timing st after -> ExMulDispatch.checked p ->
 ExMulIssue.chosen (pack p) q f t -> flag st (id q)=false ->
 forall k o w,sample p k o w -> tie t k o w -> word after (id k)=word st (id k).
Proof.
 intros (d & a & H & _ & R & J & U) (T & L & M & _) (X&Y&A&B&C&D&E).
 pose proof (ExMulMask.payload _ _ H _ A) as P. rewrite X in P.
 pose proof (ExMulMask.payload _ _ H _ B) as Q. rewrite Y in Q.
 pose proof (tap_bit _ _ H _ _ _ D) as G.
 pose proof (ExMulWinner.read_word _ _ H _ _ _ C
    (LoadLogic.mux _ _ H _ _ _ 257 _ _ _ _ _ _ E ltac:(lia) G P Q)) as Z.
 change (word st (id (pack p))=if flag st (id q) then data st f else data st t) in Z.
 destruct (ExMulMask.payload _ _ H _ T) as [O V].
 assert (S:rd d st (id (load p)) = value 257 (cleared (word st (id (pack p))) (word st (id (mask p))))).
 { exact (masked_value _ _ H _ 257 _ true _ M ltac:(lia) O R V). }
 rewrite (proj1 (typed _ _ H _ _ _ _ L)) in S.
 assert (D0:word st (id (load p)) = cleared (word st (id (pack p))) (word st (id (mask p)))).
 { unfold word at 1. rewrite S. reflexivity. }

 intro N. rewrite N in Z.
 intros k o w K (B0&W0).
 pose proof (Capture.capture _ _ _ J U _ _ _ K) as K0.
 unfold Capture.sample in K0. cbn [Capture.shifted ReadZero.t Bus.offset Bus.size] in K0. rewrite andb_false_r in K0.
 change (word after (id k)=field (word st (id (load p))) o w) in K0.
 destruct (StqFastTypeQBHeldSlice.project _ _ _ _ _ _ H B B0) as (B1&B2&B3&B4).
 rewrite Y in B3. rewrite K0,D0,Z.
 destruct W0 as [L0|[-> ->]];[rewrite high by lia|rewrite ExAluIssue.clear_low];exact B4.
Qed.
Definition pins t p m :=
 tie t (dest p) 184 7 /\ tie t (src1 p) 152 32 /\ tie t (src2 p) 120 32 /\
 tie t (func p) 102 3 /\ tie t (isword p) 105 1 /\ tie t (ExAluIssue.opkind m) 0 5 /\
 tie t (ExAluIssue.funct m) 95 7 /\ tie t (ExAluIssue.imm m) 106 1 /\ tie t (ExAluIssue.pcsel m) 107 1 /\
 tie t (ExAluIssue.enable m) 109 1.
Definition carry st after p m :=
 word after (id (dest p))=word st (id (dest p)) /\
 word after (id (src1 p))=word st (id (src1 p)) /\
 word after (id (src2 p))=word st (id (src2 p)) /\
 word after (id (func p))=word st (id (func p)) /\
 word after (id (isword p))=word st (id (isword p)) /\
 word after (id (ExAluIssue.opkind m))=word st (id (ExAluIssue.opkind m)) /\
 word after (id (ExAluIssue.funct m))=word st (id (ExAluIssue.funct m)) /\
 word after (id (ExAluIssue.imm m))=word st (id (ExAluIssue.imm m)) /\
 word after (id (ExAluIssue.pcsel m))=word st (id (ExAluIssue.pcsel m)) /\
 word after (id (ExAluIssue.enable m))=word st (id (ExAluIssue.enable m)).
Lemma unchanged init env s j q p m t f l:
 DutTrace.legal init env s j -> (0<q<j)%nat ->
 ExMulDispatch.checked p -> ExAluIssue.valid p m -> ExMulIssue.chosen (pack p) l f t ->
 pins t p m ->
 (forall v, (q<v<j)%nat -> flag (fst(s v)) (id l)=false) ->
 (forall v, (q<=v<j)%nat -> flag (fst(s v)) PhysicalGuard.running=true) ->
 carry (fst(s(S q))) (fst(s j)) p m.
Proof.
 intros L Q C M Y T F R.
 refine (Pipeline.stable (fun a b=>carry b a p m) _ _
   (DutTrace.legal init env s) (fun k=>fst(s k))
   (fun k=>flag (fst(s k)) (id l)=false /\ flag (fst(s k)) PhysicalGuard.running=true)
   (DutEdge.previous init env s) _ (S q) j L ltac:(lia) _).
 - intros;repeat split.
 - intros a b c (A&B&D&E&G&I&J&K&U&V) H. unfold carry.
   rewrite A,B,D,E,G,I,J,K,U,V. exact H.
 - intros v Lv [No Run].
 pose proof (latched _ _ _ _ _ _ (GprLastPath.timing _ _ _ _ Lv Run) C Y No) as A.
 destruct C as (_&_&_&C0&C1&C2&C3&C4). destruct M as (C5&C6&C7&C8&C9).
 destruct T as (T0&T1&T2&T3&T4&T5&T6&T7&T8&T9).
 unfold carry. rewrite (A _ _ _ C0 T0),(A _ _ _ C1 T1),(A _ _ _ C2 T2),(A _ _ _ C3 T3),(A _ _ _ C4 T4),(A _ _ _ C5 T5),(A _ _ _ C6 T6),(A _ _ _ C7 T7),(A _ _ _ C8 T8),(A _ _ _ C9 T9). repeat split.
 - intros;split;[apply F|apply R];lia.
Qed.
End NpcDeepLdIqCarry.
