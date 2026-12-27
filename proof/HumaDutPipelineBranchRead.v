From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchExtract HumaDutMatchTree
 HumaDutMatchFtqLogic HumaDutStqWrite.

From Huma Require Import HumaDutNpcDeepIqLayout HumaDutNpcDeepIqStage HumaDutGprOpIqPacket.

From Huma Require Import HumaDutCsrPathIqSrcFf.
From Huma Require Import HumaDutPipelineBranchFields HumaDutCsrPathIqSrc HumaDutNpcDeepIqHistory
 HumaDutNpcDeepIqActive HumaDutNpcDeepIqRead HumaDutNpcDeepIqWrite HumaDutNpcDeepIqRoute
 HumaDutPipelineIssue HumaDutRobDoneIssueData HumaDutNpcDeepIqTree HumaDutNpcDeepSrcPins
 HumaDutCsrPathIqRs1 HumaDutStqFastTypeQBDTag.
Module PipelineBranchRead.
Import WbRobRetained MatchTree MatchExtract NpcDeepIqLayout NpcDeepIqStage CsrPathIqSrcFf CsrPathIqSrc NpcDeepIqHistory.
Lemma metadata st a p : let z:=contents st (merged_bus a) in
 cut z (start p) (width p)=cut (word st (id (source a))) (start p) (width p).
Proof.
 intros z. unfold z,merged_bus. cbn [contents width_of_tree].
 change (cut (parts (cut (word st (id (source a))) 70 95)
   (parts (word st (id (flags32 a))) (cut (word st (id (source a))) 0 38) 32 38) 95 70)
   (start p) (width p)=cut (word st (id (source a))) (start p) (width p)).
 unfold cut at 1. rewrite StqWrite.cut_split by (destruct p;cbn [start width];lia).
 destruct p;cbn [start width].
 - exact (nested (word st (id (source a))) 70 95 81 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 74 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 55 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (nested (word st (id (source a))) 70 95 54 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Theorem step init env s j i :
 DutTrace.legal init env s (S j) -> (i<32)%nat ->
 let st:=fst (s j) in flag st PhysicalGuard.running=true ->
 same (held (fst (s (S j))) i)
  (if active st i then word st (id (fresh i)) else held st i).
Proof.
 intros L I st R.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H B]].
 pose proof (proj2 (Retire.reset_path _ _ _ H B)) as Z. fold st in Z.
 unfold flag,word in R. rewrite Z in R.
 destruct (MatchDecodeBus.powered _) eqn:E;[|discriminate].
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (verified _ I) as (T & W & D & F & V).
 pose proof (MatchDecodeBus.mask d st _ _ _ 165 _ _ _ H B F ltac:(lia)
   (evaluate _ _ _ H V)) as A.
 destruct (fields _ I) as [Good Width].
 pose proof (evaluate _ _ _ H Good) as Old. rewrite Width in Old.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H _ _ _ 165 _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ H _ _ _ T) (PhysicalPc.get d st H _ _ _ _ W) Old)) as M.
 intro p. rewrite (PipelineBranchFields.sampled _ _ _ _ _ J U I). fold st.
 rewrite A. pose proof (metadata st (cell i) p) as Y. rewrite M in Y. exact Y.
Qed.

Theorem arrived init env s t m j l :
 DutTrace.legal init env s j ->
 (forall q,(S t<=q<j)%nat -> flag (fst (s q)) PhysicalGuard.running=true) ->
 path s t m j l -> same (word (fst(s j)) (RobIssueData.channel l))
  (GprOpIqPacket.payload (MatchTree.contents (fst(s (S t))) (NpcDeepIqTree.bus m))).
Proof.
 intros L Run (i&p&B&M&O&Put&Take).
 pose proof (PipelineIssue.transfer 32 5 2 held active (fun i=>id (fresh i)) 
   NpcDeepIqLayout.port arg put take same ltac:(intro;unfold same;auto) CsrPathIqSrc.trans step
   NpcDeepIqActive.fire NpcDeepIqWrite.write NpcDeepIqRead.read
   init env s t j i p (idx l) L Run B (idxBound l) Put Take) as C.
 rewrite (port_eq _ (proj1 O)) in C. rewrite (showChannel l).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(pose proof (proj1 B);lia))) as [d H].
 rewrite (NpcDeepIqRoute.forwarded _ _ H _ _ M O) in C.
 exact C.
Qed.
Definition enables i:=ReadZero.id (NpcDeepSrcPins.pair (NpcDeepSrcPins.row i)).
Lemma pins i:(i<8)%nat ->
 let b:=NpcDeepIqTree.bus i in let a:=CsrPathIqRs1.ren i in let c:=StqFastTypeQBDTag.operand i in
 seek b 154 7=Some (a,0) /\ seek b 147 7=Some (c,0) /\
 seek b 128 1=Some (enables i,0) /\ seek b 127 1=Some (id (StqFastTypeQBDTag.low i),0) /\
 located 848 (886+35*i) a 7 /\ located 848 (890+35*i) c 7.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition routed st i z :=
 cut z 151 7=word st (CsrPathIqRs1.ren i) /\
 cut z 144 7=word st (StqFastTypeQBDTag.operand i) /\
 cut z 125 1=cut (word st (enables i)) 0 1 /\
 cut z 124 1=cut (word st (id (StqFastTypeQBDTag.low i))) 0 1.
Lemma wires d st i z : observed d st -> (i<8)%nat ->
 CsrPathIqSrc.same z (GprOpIqPacket.payload (contents st (NpcDeepIqTree.bus i))) -> routed st i z.
Proof.
 intros H I S. destruct (pins _ I) as (A&B&C&D&W&V).
 pose proof (NpcDeepIqTree.well_bus i I) as T. pose proof (proj1 (NpcDeepIqTree.wires _ I)) as Y.
 pose proof (S Tag1) as X1. pose proof (S Tag2) as X2. pose proof (S En1) as E1. pose proof (S En2) as E2.
 cbn [start width] in X1,X2,E1,E2.
 unfold routed. rewrite X1,X2,E1,E2,!GprOpIqPacket.high by lia.
 split;[exact (MatchExtract.full _ _ _ 154 7 _ H T ltac:(lia) ltac:(lia) ltac:(lia) A (proj1 (PhysicalPc.get _ _ H _ _ _ _ W)))|].
 split;[exact (MatchExtract.full _ _ _ 147 7 _ H T ltac:(lia) ltac:(lia) ltac:(lia) B (proj1 (PhysicalPc.get _ _ H _ _ _ _ V)))|].
 exact (conj (extract _ _ 128 1 _ _ T ltac:(lia) ltac:(lia) ltac:(lia) C)
   (extract _ _ 127 1 _ _ T ltac:(lia) ltac:(lia) ltac:(lia) D)).
Qed.
End PipelineBranchRead.
