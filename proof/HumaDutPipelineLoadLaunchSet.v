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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus.
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData HumaDutNpcDeepLdIqLsuPort HumaDutExMulCapture HumaDutCapture.
From Huma Require Import HumaDutPipelineWriteIndex HumaDutPipelineWriteDuplicate
 HumaDutMatchDecodeBus HumaDutStqFastTypeQBHeldFeedback HumaDutRobFlags.
From Huma Require Import HumaDutPipelineWriteL3 HumaDutPipelineWriteMux HumaDutPipelineWriteRows.
From Huma Require Import HumaDutPipelineWriteLaunch HumaDutNpcDeepLdDirect
 HumaDutNpcDeepLdEligible HumaDutNpcDeepLdIqLsuPriority HumaDutExLoadQueue.
From Huma Require Import HumaNative HumaDutGuard HumaDutPipelineWriteDcl HumaDutPc.
Module PipelineLoadLaunchSet.
Import PipelineWriteL3 NpcDeepLdIqLsuPort.
Definition bank i:=fst (fst (fst (PipelineWriteIndex.route i))).
Lemma pins i:(14<=i<18)%nat ->
 id (bank i)=bank_id i /\ atwidth (bank i) 6 /\ drives (v (path i)) 1 (NpcDeepLdDirect.checkbit (bank i)).
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Definition enabled d i:=flag d (id (m (path i))).
Definition slot d i:=if flag d (NpcDeepLdIqLsuHasData.selected i)
 then word d (PipelineWriteIndex.index i) else PipelineWriteIndex.response d i.
Definition selected d q r:=let i:=PipelineWriteDuplicate.index_of r in enabled d i && (slot d i=?q).
Definition lanes d q:=filter (selected d q) ExLoadQueue.lanes.
Definition ready pins e q:=MatchDecodeBus.powered pins && Z.testbit (ArbBus.val e NpcDeepLdEligible.direct) q.
Lemma live init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 let d:=fst(s j) in let e:=fst(s(S j)) in
 flag e (94362+2*(Z.of_nat i-14))=enabled d i && ready (env j) e (word e (bank_id i)).
Proof.
 intros M I d e. destruct (verify i I) as (Y&A&B&C&E&_). rewrite <-Y.
 destruct (Frame.at_edge _ _ _ _ M) as [b H].
 destruct (pins i I) as [F [G R0]].
 unfold e,d. rewrite (ReadRoute.bit_value _ _ _ _ (logical b _ H _ _ _ _ _ C (RobFlags.bit_at _ _ H _ A) (tap_bit _ _ H _ _ _ B))).
 rewrite (NpcDeepLdDirect.check _ _ H _ _ G R0),F.
 destruct (DutEdge.at_edge _ _ _ _ M) as [a0 [D U]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [a [J R]].
 assert (K:Capture.ff 4 (ExMulCapture.direct (ReadZero.L 245617 855 766) 4) (ExMulCapture.direct (ReadZero.L 282911 584 841) 4))
   by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ D U _ _ _ K) as Z.
 change (word (fst(s(S j))) 245617=word (fst(s j)) 282911) in Z.
 pose proof PipelineWriteLaunch.valid as Valid.
 pose proof (ArbBus.driven _ _ bus 282911 584 841 _ J R Valid ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as W.
 cbn [pick mark t key offset id]. rewrite Z,W. unfold ready.
 destruct (MatchDecodeBus.powered (env j)) eqn:T.
 - pose proof (ArbBus.slice a _ bus (Z.of_nat i-14) 1 _ J Valid ltac:(lia) ltac:(lia)
       ltac:(change (Z.of_nat i-14+1<=4);lia) E) as Slice.
   unfold StqWrite.cut in Slice. rewrite Slice. reflexivity.
 - rewrite bitSlice_alt by lia. unfold bitSlice'.
   rewrite Z.div_0_l,Z.mod_0_l by (apply Z.pow_nonzero;lia). now rewrite andb_false_r.
Qed.
Lemma gate init env s j q r:DutTrace.legal init env s (S j) -> In r ExLoadQueue.lanes ->
 NpcDeepLdIqLsuPriority.matches (fst(s(S j))) q r =
 selected (fst(s j)) q r && ready (env j) (fst(s(S j))) q.
Proof.
 intros M X. destruct (PipelineWriteDuplicate.layout _ X) as (I&B&C).
 unfold NpcDeepLdIqLsuPriority.matches,selected. cbv zeta.
 rewrite B,C,(live _ _ _ _ _ M I),(PipelineWriteIndex.next _ _ _ _ _ M I).
 fold (slot (fst(s j)) (PipelineWriteDuplicate.index_of r)).
 destruct (Z.eqb_spec (slot (fst(s j)) (PipelineWriteDuplicate.index_of r)) q) as [<-|N].
 - now rewrite !andb_true_r.
 - now rewrite !andb_false_r.
Qed.
Theorem exact_lanes init env s j q:DutTrace.legal init env s (S j) ->
 (exists r,In r (NpcDeepLdIqLsuPriority.inputs (fst(s(S j))) q)) ->
 NpcDeepLdIqLsuPriority.inputs (fst(s(S j))) q=lanes (fst(s j)) q.
Proof.
 intros M (r&U). apply filter_In in U as [X T].
 rewrite (gate _ _ _ _ _ _ M X) in T. apply andb_prop in T as [_ G].
 unfold NpcDeepLdIqLsuPriority.inputs,lanes. apply filter_ext_in.
 intros u Y. now rewrite (gate _ _ _ _ _ _ M Y),G,andb_true_r.
Qed.
Lemma issue a st i:observed a st -> (14<=i<18)%nat ->
 enabled st i=(flag st (id (sel i)) ||
   (flag st (id (k (path i))) && flag st (id (e (path i))) &&
    flag st (id (r (path i))) && flag st (id (l (path i))))).
Proof.
 intros H I. destruct (verify _ I) as (_&_&_&_&_&O&V&D&P&A&R&J&B&K).
 pose proof (tap_bit _ _ H _ _ _ V) as U.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) as W.
 assert (F:PhysicalGuard.read a st (id (m (path i)))
   (flag st (id (sel i)) || flag st (id (n (path i))))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ O).
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in U,W.
   rewrite U,W. destruct (flag st (id (sel i))),(flag st (id (n (path i))));reflexivity. }
 unfold enabled. rewrite (ReadRoute.bit_value _ _ _ _ F).
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D
   (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) (tap_bit _ _ H _ _ _ P))).
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ A
   (tap_bit _ _ H _ _ _ (width_of _ _ _ J)) (tap_bit _ _ H _ _ _ R))).
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ J
   (tap_bit _ _ H _ _ _ K) (tap_bit _ _ H _ _ _ B))). reflexivity.
Qed.
Lemma returned a st q i:observed a st -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned st q i -> flag st (id (sel i))=false -> enabled st i=true.
Proof.
 intros H I (Valid&Tag&Hit&Idx&Bank) Y.
 rewrite (issue _ _ _ H I),Y.
 destruct (PipelineWriteDcl.verify i I) as (A&B&C&D&G&T).
 pose proof (PipelineWriteMux.decode _ _ true _ H I) as Eq.
 change (flag st (id (e (path i)))=flag st (PipelineWriteRows.bank true (PipelineWriteIndex.response st i))) in Eq.
 rewrite Idx,Bank in Eq.
 assert (Top:PhysicalGuard.read a st (id (fst (PipelineWriteDcl.access i))) true).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ D).
   pose proof (RobFlags.bit_at _ _ H _ B) as Z0.
   unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite Z0,Tag. reflexivity. }
 assert (Rep:PhysicalGuard.read a st (id (r (path i))) true).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ T).
   destruct (PhysicalPc.get _ _ H _ _ _ _ C) as [_ Z0].
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Z0. rewrite Z0,Hit. reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G (tap_bit _ _ H _ _ _ A) Top)),
   Valid,Eq,(ReadRoute.bit_value _ _ _ _ Rep).
 assert (Neg:drives (l (path i)) 1 (VExprUniOp VUniNot (op (sel i)))).
 { assert (X:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
   destruct X as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate. }
 assert (Last:PhysicalGuard.read a st (id (l (path i))) true).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ Neg).
   destruct (verify _ I) as (_&_&_&_&_&_&V&_).
   pose proof (tap_bit _ _ H _ _ _ V) as Z0. rewrite Y in Z0.
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in Z0. rewrite Z0. reflexivity. }
 now rewrite (ReadRoute.bit_value _ _ _ _ Last).
Qed.
End PipelineLoadLaunchSet.
