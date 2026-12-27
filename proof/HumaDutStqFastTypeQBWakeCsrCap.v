From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import Bus LoadLogic.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutStqWrite.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutGprIqOneHot HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowReady.

From Huma Require Import HumaDutCsrPathRowRead HumaDutCsrPathIq HumaDutCsrPathIqFf
 HumaDutCsrPathRowHistory HumaDutCsrPathRowIssue HumaDutGprIqRead HumaDutCsrNormalSlotMux
 HumaDutCsrNormalIssue HumaDutStqDataTag.

Module StqFastTypeQBWakeCsrCap.
Import CsrPathRowIssue CsrNormalSlotMux CsrPathRowReady GprIqLayout StqDataTag.
Lemma cap d st : observed d st -> word st 237013=6 -> flag st 15821=true.
Proof.
 intros H Y. pose proof (proj2 (PhysicalPc.get _ _ H 237013 5 849 1041 ltac:(vm_compute;auto))) as X.
 rewrite Y in X. unfold rd in X.
 assert (R17321:rd d st 17321=value 1 0).
 { apply (Frame.compute _ _ H 17321 1 3 710 (VExprBinOp VBinEq (node 237013) (RV.lit 5 1)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X. reflexivity. }
 assert (R17322:rd d st 17322=value 1 1).
 { apply (Frame.compute _ _ H 17322 1 3 711 (VExprBinOp VBinEq (node 237013) (RV.lit 5 6)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X. reflexivity. }
 assert (R17323:rd d st 17323=value 1 0).
 { apply (Frame.compute _ _ H 17323 1 3 712 (VExprBinOp VBinEq (node 237013) (RV.lit 5 7)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X. reflexivity. }
 assert (R17324:rd d st 17324=value 1 0).
 { apply (Frame.compute _ _ H 17324 1 3 713 (VExprBinOp VBinEq (node 237013) (RV.lit 5 8)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X. reflexivity. }
 assert (R17325:rd d st 17325=value 1 0).
 { apply (Frame.compute _ _ H 17325 1 3 714 (VExprBinOp VBinEq (node 237013) (RV.lit 5 9)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X. reflexivity. }
 assert (R17326:rd d st 17326=value 1 0).
 { apply (Frame.compute _ _ H 17326 1 3 715 (VExprBinOp VBinEq (node 237013) (RV.lit 5 10)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X. reflexivity. }
 assert (R17327:rd d st 17327=value 1 0).
 { apply (Frame.compute _ _ H 17327 1 3 716 (VExprBinOp VBinEq (node 237013) (RV.lit 5 11)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X. reflexivity. }
 assert (R17328:rd d st 17328=value 1 0).
 { apply (Frame.compute _ _ H 17328 1 3 717 (VExprBinOp VBinEq (node 237013) (RV.lit 5 12)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X. reflexivity. }
 assert (R17329:rd d st 17329=value 1 0).
 { apply (Frame.compute _ _ H 17329 1 3 718 (VExprBinOp VBinEq (node 237013) (RV.lit 5 13)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X. reflexivity. }
 assert (R17330:rd d st 17330=value 1 0).
 { apply (Frame.compute _ _ H 17330 1 3 719 (VExprBinOp VBinEq (node 237013) (RV.lit 5 14)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X. reflexivity. }
 assert (R17332:rd d st 17332=value 1 0).
 { apply (Frame.compute _ _ H 17332 1 3 721 (VExprBinOp VBinEq (node 237013) (RV.lit 5 16)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite X. reflexivity. }
 assert (R:PhysicalGuard.read d st 15821 true).
 { apply (Frame.compute _ _ H 15821 1 21 85 (VExprUniOp VUniOr (join 17 11 (join 6 4 (join 2 1 (node 17332) (RV.lit 1 0)) (join 4 2 (join 2 1 (node 17330) (node 17329)) (join 2 1 (node 17328) (node 17327)))) (join 11 7 (join 4 2 (join 2 1 (node 17326) (node 17325)) (join 2 1 (node 17324) (node 17323))) (join 7 2 (join 5 4 (node 17322) (RV.lit 4 0)) (join 2 1 (node 17321) (RV.lit 1 0)))))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in *.
   rewrite R17321,R17322,R17323,R17324,R17325,R17326,R17327,R17328,R17329,R17330,R17332. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ R).
Qed.
Lemma before init env s t p q :
 DutTrace.legal init env s p -> entry s t p O O -> load (fst(s p))=true ->
 (S t<q<=p)%nat ->
 live (fst(s q)) O=true /\ word (fst(s q)) 237013=6.
Proof.
 intros L [[T [I U]] [_ Y]] C Q.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (CsrPathRowRead.current _ _ O O H ltac:(lia) I Y) as V.
 rewrite (CsrNormalIssue.accepted _ _ H) in C. unfold CsrNormalIssue.handshake in C.
 apply andb_true_iff in C as [_ E]. apply Z.eqb_eq in E.
 change (StqWrite.cut (word (fst(s p)) (arg O)) 0 5=6) in E.
 rewrite (GprIqRead.read _ _ O O H ltac:(lia) (GprIqOneHot.selected _ _ O O H ltac:(lia) I Y)) in E.
 clear H Y. assert (D:live (fst(s q)) O=true /\ StqWrite.cut (held (fst(s q)) O) 0 5=6).
 { induction p as [|p IH];[lia|]. destruct (Nat.eq_dec (S p) q) as [<-|A];[auto|].
   destruct (CsrPathRowHistory.previous _ _ _ _ O L I V) as [R B].
   pose proof (CsrPathIq.step _ _ _ _ O L I (proj2 (proj2 R))) as F.
   rewrite (U p ltac:(lia)) in F. specialize (F CsrPathIqFf.Op).
   change (StqWrite.cut (held (fst(s(S p))) O) 0 5=StqWrite.cut (held (fst(s p)) O) 0 5) in F.
   rewrite F in E. refine (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) (fun w P=>U w ltac:(lia)) E ltac:(lia) _).
   destruct B as [B|B];[rewrite (U p ltac:(lia)) in B;discriminate|exact B]. }
 destruct D as [V0 E0]. split;[exact V0|].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q L ltac:(lia))) as [e J].
 rewrite <-E0. symmetry. destruct (fields O I) as [W B].
 exact (MatchExtract.full _ _ _ 0 5 237013 J W ltac:(lia) ltac:(lia) ltac:(rewrite B;lia)
   (CsrPathIqFf.position O CsrPathIqFf.Op)
   (proj1 (PhysicalPc.get _ _ J 237013 5 849 1041 ltac:(vm_compute;auto)))).
Qed.
End StqFastTypeQBWakeCsrCap.
