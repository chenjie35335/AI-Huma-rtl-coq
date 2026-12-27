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
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutArbKill HumaDutCsrIrq HumaDutExDiv.

From Huma Require Import HumaDutPipelineWakeDivIssue HumaDutExDivSign.
From Huma Require Import HumaDutPipelineWakeInput HumaDutNpcDeepLdIqDivMask HumaDutNpcDeepLdIqDeny.
From Huma Require Import HumaDutPipelineWakeSocket.
From Huma Require Import HumaDutPipelineWakeActive.
Module PipelineWakeComb.
Import ExDiv ExDivSign NpcDeepLdIqDeny PipelineWakeInput.
Lemma control d st c : observed d st -> checks c ->
 let l:=sel st (busy c) && negb (sel st (kill c)) in
 sel st (accept c)=(sel st (en c) && negb l) /\
 sel st (done c)=(l && Nat.eqb (Z.to_nat (word st (id (cnt c)))) 0).
Proof.
 intros H (W & C & K & E & T & A & S & F & D & I & X & P & Y & R & J & M & L &
         N & Q & G & V & Z0 & SC & SB) l.
 pose proof (ArbKill.invert d st H _ _ _ _ _ A (tap_bit _ _ H _ _ _ K)) as a.
 pose proof (CsrIrq.land d st H _ _ _ _ _ _ _ S (tap_bit _ _ H _ _ _ W) a) as b.
 pose proof (ArbKill.invert d st H _ _ _ _ _ I b) as j.
 pose proof (CsrIrq.land d st H _ _ _ _ _ _ _ X (tap_bit _ _ H _ _ _ E) j) as ac.
 destruct (countdown d st H _ _ _ _ _ _ _ C F N Q G ac) as [f g].
 split;[exact (ReadRoute.bit_value _ _ _ _ ac)|].
 exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H _ _ _ _ _ _ _ D b f)).
Qed.
Lemma enter init env s p b :
 DutTrace.legal init env s (S p) -> PrfEdge.timing (fst(s p)) (fst(s(S p))) ->
 PipelineWakeDivIssue.accepted (fst(s p)) (unit b) ->
 let st:=fst(s(S p)) in
 flag st 89879=false -> (flag st 236994=true ->
 Z.land (NpcDeepLdIqDivMask.initial_mask st b) (word st 165934)=0) ->
 sel st (accept (lane b))=true /\ snd (fst (result st b))=PipelineWakeDivIssue.dest (fst(s p)) (unit b) /\
 snd (result st b)=true.
Proof.
 intros L T A st F K. destruct (loaded _ _ _ T A) as [X [Y R]]. split;[|exact R].
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (PipelineWakeActive.available _ _ _ _ _ L X) as B. fold st in B,Y.
 rewrite (proj1 (control _ _ _ H (checked b))). unfold sel.
 rewrite B. rewrite (PipelineWakeSocket.nominal _ _ b H ltac:(unfold flag;rewrite Y;reflexivity) F K). reflexivity.
Qed.
End PipelineWakeComb.
