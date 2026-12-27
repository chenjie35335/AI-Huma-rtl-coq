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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul .
Module StqFastTypeQBHeldSlice.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Fixpoint found t o w k : Prop :=
 match t with
 | Pin v p => o=0 /\ w=v /\ Bus.key p=k /\ Bus.offset p=None
 | Lit _ _ =>False
 | Cat a b => if o <? width b then found b o w k else found a (o-width b) w k
 end.
Lemma project d st t o w k :
 observed d st -> valid t -> found t o w k ->
 0<=o /\ 0<w /\ o+w<=width t /\ StqWrite.cut (data st t) o w=word st k.
Proof.
 intro H. induction t as [v p|v z|a I b J] in o |- *;cbn [valid found width data];[|contradiction|].
 - intros [P A] [-> [-> [<- E]]]. destruct p as [n m off page ix]. cbn in E. subst off.
   destruct A as [Y U]. cbn in U. subst m.
   split;[lia|]. split;[lia|]. split;[lia|].
   rewrite StqWrite.cut_zero by lia. apply Z.mod_small.
   exact (proj1 (PhysicalPc.get _ _ H n v page ix Y)).
 - intros (P&Q&A&B) F. destruct (o <? width b) eqn:E.
   + destruct (J o B F) as (U&V&X&Y).
     split;[lia|]. split;[lia|]. split;[lia|].
     rewrite StqWrite.cut_split,E by lia. exact Y.
   + destruct (I _ A F) as (U&V&X&Y).
     split;[lia|]. split;[lia|]. split;[lia|].
     rewrite StqWrite.cut_split,E by lia. exact Y.
Qed.
Definition tied p t k o w :=
 found t o w (id k) /\ (o=0 /\ w=5 \/ 58<=o) /\ w<>6 /\
 Capture.ff w (direct k w) (ReadZero.t (load p) 257 o).
Lemma latched st after p t f q :
 PrfEdge.timing st after -> ExMulDispatch.checked p ->
 ExMulIssue.chosen (pack p) q f t -> flag st (id q)=false ->
 forall k o w,tied p t k o w -> word after (id k)=word st (id k).
Proof.
 intros (d & a & H & _ & R & J & U) (T & L & M & _) (X&Y&A&B&C&D&E) N.
 pose proof (ExMulMask.payload _ _ H _ A) as P. rewrite X in P.
 pose proof (ExMulMask.payload _ _ H _ B) as Q. rewrite Y in Q.
 pose proof (tap_bit _ _ H _ _ _ D) as G. rewrite N in G.
 pose proof (ExMulWinner.read_word _ _ H _ _ _ C
    (LoadLogic.mux _ _ H _ _ _ 257 _ _ _ _ _ _ E ltac:(lia) G P Q)) as Z.
 change (word st (id (pack p))=data st t) in Z.
 destruct (ExMulMask.payload _ _ H _ T) as [O V].
 assert (S:rd d st (id (load p)) = value 257 (cleared (word st (id (pack p))) (word st (id (mask p))))).
 { exact (masked_value _ _ H _ 257 _ true _ M ltac:(lia) O R V). }
 rewrite (proj1 (typed _ _ H _ _ _ _ L)) in S.
 assert (D0:word st (id (load p)) = cleared (word st (id (pack p))) (word st (id (mask p)))).
 { unfold word at 1. rewrite S. reflexivity. }
 intros k o w (B0&R0&W0&K).
 destruct (project _ _ _ _ _ _ H B B0) as (V1&V2&V3&V4).
 rewrite Y in V3. pose proof (Capture.capture _ _ _ J U _ _ _ K) as K0.
 unfold Capture.sample,Capture.shifted in K0. cbn [Bus.offset] in K0.
 rewrite (proj2 (Z.eqb_neq _ _) W0) in K0.
 change (word after (id k)=field (word st (id (load p))) o w) in K0.
 rewrite K0,D0,Z. destruct R0 as [[-> ->]|R0].
 - rewrite ExAluIssue.clear_low. exact V4.
 - rewrite high by lia. exact V4.
Qed.
End StqFastTypeQBHeldSlice.
