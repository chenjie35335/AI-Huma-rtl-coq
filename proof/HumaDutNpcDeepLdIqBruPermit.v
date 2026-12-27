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

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutMatchDispatch.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchExtract HumaDutMatchFtqLogic
 HumaDutStqWrite HumaDutWbRobEnqueue.
From Huma Require Import HumaDutGprOriginMatch.

From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermit.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutNpcDeepLifeGiven HumaDutWbRobEnqueue.

From Huma Require Import HumaDutNpcDeepSrcCircuit HumaDutNpcDeepSrcPins HumaDutNpcDeepBundle
 HumaDutNpcDeepFlow HumaDutNpcDeepInverse.
Module NpcDeepLdIqBruPermit.
Import NpcDeepSrcPins MatchExtract.
Theorem permit init env s t m :
 DutTrace.legal init env s (S t) -> (m<8)%nat ->
 let st:=fst(s(S t)) in NpcDeepLifeGiven.branch st m ->
 cut (word st (id (pair (row m)))) 1 1=0.
Proof.
 intros L M st Br. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 set (v:=NpcDeepFlow.rb NpcDeepFlow.Kind st m).
 set (p:=MatchDispatch.f21 (WbRobEnqueue.lane m)).
 assert (T:proper 5 p /\ v=StqWrite.cut (pick st 5 p) 0 5).
 { unfold p,v. do 8 (destruct m;[split;[vm_compute;auto|reflexivity]|]);lia. }
 assert (K:NpcDeepInverse.branch v=true).
 { rewrite (proj2 T),StqWrite.cut_zero,(Z.mod_small _ _ (proj1 (good_tap d st H 5 p ltac:(lia) (proj1 T)))) by lia. exact Br. }
 destruct (NpcDeepSrcPins.pins _ M) as (_&E&D&_&B&_&Q&_).
 assert (Clear:((v=?1)||(v=?2))=false -> flag st (id (rdflag (row m)))=false).
 { intro N. unfold NpcDeepInverse.branch in K. rewrite !orb_true_iff,!Z.eqb_eq in K.
   rewrite orb_false_iff,!Z.eqb_neq in N.
   assert (F:NpcDeepFlow.wb NpcDeepFlow.Kind (fst(s t)) m=4).
   { rewrite <-(NpcDeepFlow.latchR _ _ _ _ _ _ L M). fold st v. tauto. }
   pose proof (DutEdge.previous _ _ _ _ L) as Lt.
   pose proof (NpcDeepBundle.sent _ _ _ _ _ Lt M) as Y.
   change (NpcDeepBundle.safe (GprOriginMatch.insn (word (fst(s t)) (MatchDecodeBus.in_key m))) (NpcDeepFlow.wb NpcDeepFlow.Kind (fst(s t)) m) (NpcDeepFlow.wb NpcDeepFlow.Imm (fst(s t)) m) (NpcDeepFlow.wb NpcDeepFlow.Fn3 (fst(s t)) m)) in Y.
   destruct (Y ltac:(rewrite F;reflexivity)) as [A [U _]].
   rewrite F in U.
   assert (P:GprPermitFlow.rb st m=0).
   { unfold st. rewrite (GprPermitFlow.latchR _ _ _ _ _ L M).
     apply (GprPermit.sent _ _ _ _ _ Lt M). right. destruct A as [A|[A|A]];[exact A|rewrite A in U;discriminate|rewrite A in U;discriminate]. }
   change (StqWrite.cut (word st (GprPermitFlow.ren m)) 0 1=0) in P.
   assert (R:GprPermitFlow.ren m=id (rdflag (row m))) by (do 8 (destruct m;[reflexivity|]);lia).
   rewrite R,StqWrite.cut_zero,(Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ D))) in P by lia.
   unfold flag. rewrite P. reflexivity. }
 destruct (NpcDeepSrcCircuit.bits d st H _ M) as [Y _]. fold v in Y.
 pose proof (tap_bit _ _ H _ _ _ E) as X.
 pose proof (tap_bit _ _ H _ _ _ D) as W.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ B)) as P.
 set (a:=flag st (id (mid (row m)))) in *.
 set (b:=flag st (id (en (row m)))) in *.
 set (c:=flag st (id (rdflag (row m)))) in *.
 assert (G:Select.good d st 2 (op (pair (row m))) (Z.b2z (if (v=?1)||(v=?2) then a else b))).
 { split;[destruct (if (v=?1)||(v=?2) then a else b);cbn;lia|].
   apply (compute _ _ H _ _ _ _ _ _ Q). unfold ev,join,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in W,X,Y,P. rewrite W,X,Y,P.
   destruct ((v=?1)||(v=?2));[destruct a,b,c;reflexivity|rewrite (Clear eq_refl);destruct a,b;reflexivity]. }
 rewrite (MatchFtqBus.same _ _ _ _ _ G). destruct (if (v=?1)||(v=?2) then a else b);reflexivity.
Qed.
End NpcDeepLdIqBruPermit.
