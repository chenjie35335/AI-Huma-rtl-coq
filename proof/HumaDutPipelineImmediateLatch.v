From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExAluIssue HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutGprLastPath HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutNpcDeepLdIqCarry.
From Huma Require Import HumaDutEdge HumaDutStore HumaDutNpcDeepLdIqFeed HumaDutStatusBits
 HumaDutCapture HumaDutStqFastTypeQBHeldSlice HumaDutPipeline HumaDutPrfEdge HumaDutExAluLogic
 HumaDutExAluUnit0 HumaDutExAluUnit1 HumaDutExAluUnit2 HumaDutExAluUnit3 HumaDutExAluUnit4
 HumaDutExAluUnit5.
Module PipelineImmediateLatch.
Import PrfEdge WbRobRetained ExMulMask ExMulDispatch NpcDeepLdIqCarry StqFastTypeQBHeldSelectAlu
 NpcDeepLdIqFeed StatusBits.
Definition unit u:=nth u [u0;u1;u2;u3;u4;u5] u0.
Definition insn_pc u:=nth u [129207;129240;129386;129476;129565;129711] 0.
Definition port u (b:bool):=ExAluLogic.imm (if b then ExAluLogic.pa (unit u) else ExAluLogic.pb (unit u)).
Definition offset (b:bool):=if b then 225 else 63.
Lemma cert u b : (u<6)%nat ->
 ExAluIssue.sample (wires u) (port u b) (offset b) 32 /\
 tie (prev u) (port u b) (offset b) 32 /\
 StqFastTypeQBHeldSlice.found (incoming u) 225 32 (insn_pc u).
Proof. intro U. destruct b;do 6 (destruct u;[vm_compute;repeat split;first [left;discriminate|right;auto|discriminate]|]);lia. Qed.
Lemma sampled st after p a o :
  PrfEdge.timing st after -> ExMulDispatch.checked p -> ExAluIssue.sample p a o 32 ->
  58<=o<=225 -> word after (id a)=field (word st (id (pack p))) o 32.
Proof.
  intros (d & z & H & _ & R & J & U) (T & L & M & _) A O.
  destruct (ExMulMask.payload _ _ H _ T) as [Q Y].
  assert (Z:rd d st (id (load p)) = NativeStore.value 257 (cleared (word st (id (pack p))) (word st (id (mask p))))).
  { exact (masked_value _ _ H _ 257 _ true _ M ltac:(lia) Q R Y). }
  rewrite (proj1 (typed _ _ H _ _ _ _ L)) in Z.
  assert (V:word st (id (load p)) = cleared (word st (id (pack p))) (word st (id (mask p)))).
  { unfold word at 1. rewrite Z. reflexivity. }
  pose proof (Capture.capture _ _ _ J U _ _ _ A) as X0.
  change (word after (id a) = field (word st (id (load p))) o 32) in X0.
  rewrite X0,V,ExMulDispatch.high by lia. reflexivity.
Qed.
Lemma latched init env s j q u :
 DutTrace.legal init env s j -> (0<q<j)%nat -> (u<6)%nat -> flag (fst(s q)) (fire u)=true ->
 (forall v, (q<v<j)%nat -> flag (fst(s v)) (fire u)=false) ->
 (forall v, (q<=v<j)%nat -> flag (fst(s v)) PhysicalGuard.running=true) ->
 let st:=fst(s q) in let wb:=fst(s j) in
 word wb (id (port u true))=word st (insn_pc u) /\
 word wb (id (port u false))=field (packet st u) 75 32.
Proof.
 intros L Q U F V R st wb.
 destruct (NpcDeepLdIqFeed.cert _ U) as (C&M&T&[l [I Y]]&A&B&P).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q L ltac:(lia))) as [d H].
 pose proof (GprLastPath.timing _ _ _ _ (prefix _ _ _ _ (S q) L ltac:(lia)) (R q ltac:(lia))) as E.
 pose proof (ExMulIssue.select _ _ _ _ _ _ H Y ltac:(rewrite I;exact F)) as D.
 assert (K:forall b,word wb (id (port u b))=field (data st (incoming u)) (offset b) 32).
 { intro b. destruct (cert _ b U) as [X [T0 _]].
   assert (G:word wb (id (port u b))=word (fst(s(S q))) (id (port u b))).
   { refine (Pipeline.stable (fun a b0:State=>word a (id (port u b))=word b0 (id (port u b))) _ _
      (DutTrace.legal init env s) (fun k=>fst(s k))
      (fun k=>flag (fst(s k)) (id l)=false /\ flag (fst(s k)) PhysicalGuard.running=true)
      (DutEdge.previous init env s) _ (S q) j L ltac:(lia) _).
     - intros;reflexivity.
     - intros a c e A0 B0. now rewrite A0,B0.
     - intros v Lv [No Run]. exact (NpcDeepLdIqCarry.latched _ _ _ _ _ _ (GprLastPath.timing _ _ _ _ Lv Run) C Y No _ _ _ X T0).
     - intros v W. rewrite I. split;[apply V|apply R];lia. }
   rewrite G,(sampled _ _ _ _ _ E C X ltac:(destruct b;cbn [offset];lia)),D. reflexivity. }
 rewrite !K. split.
 - exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ _ _ _ _ H (proj1 (proj2 (proj2 Y))) (proj2 (proj2 (cert _ true U))))))).
 - rewrite P. exact (ExAluIssue.uop_mid _ _ _ _ 63 32 ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
End PipelineImmediateLatch.
