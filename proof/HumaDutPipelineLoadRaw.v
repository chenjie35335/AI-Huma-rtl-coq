From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
From Huma Require Import HumaDutPipelineLoadLane HumaDutExLoadLast HumaDutExLoadLatest
 HumaDutExLoadTree HumaDutExLoadTimeline HumaDutExLoadRetire HumaDutReadZero HumaDutExLoadResolve.
Module PipelineLoadRaw.
Theorem last init env s j k b:DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env(S j)) in
 ExLoadLast.final s j (ExLoadRetire.robno (fst(s j)) i) k b ->
 word (fst(s(S j))) 103971 = word (fst(s k)) (ReadZero.id (ExLoadTree.raw b)).
Proof.
 intros L i F. rewrite (PipelineLoadLane.selected _ _ _ _ L).
 rewrite (ExLoadLatest.on_trace _ _ _ _ _ 6 32 (DutEdge.previous _ _ _ _ L)
   (proj1 (Slots.on_trace _ _ _ _ L)) ltac:(unfold ExLoadTimeline.supported;auto)).
 exact (ExLoadLast.exact_value _ _ _ _ _ 6 32 F).
Qed.
Theorem source init env s j addr size:DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env(S j)) in let st:=fst(s(S j)) in
 ExLoadResolve.at_write s j i addr size ->
 exists k b,ExLoadLast.final s j (ExLoadRetire.robno (fst(s j)) i) k b /\
   ExLoadResolve.pa (fst(s k)) b=addr /\ ExLoadResolve.width (fst(s k)) b=size /\
   word st 7232=Z.shiftr (word (fst(s k)) (ReadZero.id (ExLoadTree.raw b)))
    (LoadLogic.parts (bitSlice (word st 212477) 0 2) 0 2 3) mod 2^32.
Proof.
 intros L i st (k&b&F&A&W). exists k,b.
 refine (conj F (conj A (conj W _))).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold st. rewrite (PipelineLoadLane.shift _ _ H),(last _ _ _ _ _ _ L F). reflexivity.
Qed.
End PipelineLoadRaw.
