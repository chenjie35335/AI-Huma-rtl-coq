From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero Select.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutMatchExtract HumaDutMatchFtqLogic HumaDutWbRobOrdinary.
From Huma Require Import HumaDutGprOriginMatch.

From Huma Require Import HumaDutNpcDeepFlow HumaDutGprOriginMatch.
From Huma Require Import HumaDutNpcDeepSrcPins HumaDutNpcDeepSrcFlow HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPipelineOperandBranchBits HumaDutCsrPathIqOperandMask
 HumaDutNpcDeepSrcCircuit HumaDutStqFastTypeQBDTag HumaDutWbRobOrdinary.
Module CsrPathIqOperandBranch.
Import MatchExtract ReadZero NpcDeepSrcPins.
Lemma direct d st i:
 observed d st -> (i<8)%nat -> NpcDeepFlow.rb NpcDeepFlow.Kind st i=4 ->
 word st (id (en (row i)))=1 ->
 cut (word st (id (pair (row i)))) 0 1=1.
Proof.
 intros H I K A. destruct (pins _ I) as (_&E&D&_&M&_&T&_).
 pose proof (proj1 (NpcDeepSrcCircuit.bits _ _ H _ I)) as Y. rewrite K in Y.
 pose proof (tap_bit _ _ H _ _ _ E) as X.
 pose proof (tap_bit _ _ H _ _ _ D) as W.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ M)) as Z.
 unfold flag in X. rewrite A in X.
 assert (G:good d st 2 (op (pair (row i))) (if flag st (id (rdflag (row i))) then 3 else 1)).
 { split;[destruct (flag _ _);lia|].
   apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,join,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in W,X,Y,Z. rewrite W,X,Y,Z.
   destruct (flag st (id (mid (row i)))), (flag st (id (rdflag (row i))));reflexivity. }
 rewrite (MatchFtqBus.same _ _ _ _ _ G). destruct (flag _ _);reflexivity.
Qed.
Theorem sent init env s t m:
 DutTrace.legal init env s (S t) -> (m<8)%nat ->
 let z:=WbRobOrdinary.packet s t m in GprOriginMatch.insn z mod 128=99 ->
 cut z 8 1=0 -> cut z 109 5=4 ->
 cut (word (fst(s(S t))) (id (pair (row m)))) 0 1=1 /\
 word (fst(s(S t))) (id (StqFastTypeQBDTag.low m))=1.
Proof.
 intros L I z O F K.
 destruct (PipelineOperandBranchBits.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I O F) as [X Y].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [u [G U]].
 split.
 - apply (direct _ _ _ H I).
   + rewrite (NpcDeepFlow.latchR _ _ _ _ _ NpcDeepFlow.Kind L I). exact K.
   + rewrite (proj1 (pins _ I)).
     destruct (NpcDeepSrcFlow.layout NpcDeepSrcFlow.Src m I) as (_&_&_&_&_&_&FF).
     exact (eq_trans (Capture.capture _ _ _ G U _ _ _ FF) X).
 - exact (eq_trans (Capture.capture _ _ _ G U _ _ _ (CsrPathIqOperandMask.low _ I)) Y).
Qed.
End CsrPathIqOperandBranch.
