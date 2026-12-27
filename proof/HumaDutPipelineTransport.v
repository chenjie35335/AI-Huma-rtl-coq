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
From Huma Require Import HumaDutPipelineDut HumaDutMatchDecodeBus HumaDutMatchPipeEdge HumaDutMatchLatch HumaDutMatchReplay HumaDutEdge.
Module PipelineTransport.
Import PipelineDut MatchDecodeBus Bus.
Section Flow.
Context {A:Type}.
Variables (zero:A) (raw db rb wb:State->nat->A) (safe:Z->A->Prop).
Hypothesis reset:safe 0 zero.
Hypothesis pins:forall d st i, observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (raw st i).
Hypothesis latchD:forall start env s j i,
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst(s j) in db (fst(s(S j))) i =
 if powered (env j) then if take_decode st then raw st i else db st i else zero.
Hypothesis latchR:forall start env s j i,
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 rb (fst(s(S j))) i=wb (fst(s j)) i.
Hypothesis dispatch:forall start env s j i,
 DutTrace.legal start env s j -> (i<8)%nat ->
 let st:=fst(s j) in wb st i =
 if powered (env j) then if take_rename st then db st i else rb st i else zero.
Lemma decode start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 safe (fst (fst (decoded (fst(s(S j))) i))) (db (fst(s(S j))) i).
Proof.
 intros L I. pipeline_stage j L k Prev take_decode.
 rewrite (latchD _ _ _ _ _ L I).
 match goal with |- safe _ ?v => change (safe (fst (fst (decoded (MatchReplay.at_cycle s (S k)) i))) v) end.
 rewrite (MatchPipeEdge.decode _ _ _ _ _ L I). unfold MatchReplay.at_cycle.
 pipeline_cases Prev j Hold reset.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (pins _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Theorem send start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 safe (fst (fst (MatchLatch.packet (word (fst(s j)) (in_key i))))) (wb (fst(s j)) i).
Proof.
 intros L I. pipeline_stage j L k Prev take_rename.
 rewrite (input_rename _ _ _ _ _ L I),(dispatch _ _ _ _ _ L I).
 pipeline_cases Prev j Hold reset.
 - exact (decode _ _ _ _ _ L I).
 - rewrite (latchR _ _ _ _ _ L I).
   match goal with |- safe _ ?v => change (safe (fst (fst (renamed (MatchReplay.at_cycle s (S j)) i))) v) end.
   rewrite (MatchPipeEdge.rename _ _ _ _ _ L I). exact (Hold eq_refl).
Qed.
End Flow.
End PipelineTransport.
