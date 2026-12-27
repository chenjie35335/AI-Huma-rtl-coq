From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutUChain.
Import Upper.
From Huma Require Import HumaDutUData HumaDutSeqDecode HumaDutStatusBits.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
From Huma Require Import HumaDutUMux.
From Huma Require Import HumaDutNpcNextIndirect HumaDutUValue.
From Huma Require Import HumaDutBankRef HumaDutCsrNormalImmediate HumaDutStqWrite HumaDutCsrWrite.
Import NpcNextIndirect.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathTable HumaDutCsrNormalSkip HumaDutIrqPack HumaDutIrqBits HumaDutTrapLogic.

From Huma Require Import HumaDutCsrPathAccess HumaDutCsrPathLookup HumaDutCsrPathField HumaDutCsrCommands HumaDutCsrNormalRequest HumaDutReadTree15.
From Huma Require Import HumaDutModeNextFault HumaDutCsrNormalStep HumaDutCsrPathPermit.
From Huma Require Import HumaDutResultRd HumaDutCsrPathRequest HumaDutRdDecode HumaDutRdLookup HumaDutRdPlan HumaDutNoWrite HumaDutGprAddr HumaDutCsrNormalImmediate HumaDutLoadHistory.
From Huma Require Import HumaDutCsrPathMarkGate HumaDutResult HumaDutReadTree HumaDutCsrPathDenied.
Module CsrPathMarkLookup.
Import CsrPathMarkGate.
Lemma supplied d st : observed d st -> LoadDecode.accepted st=true -> CsrPathField.kind (word st 209152) ->
 ResultRd.supplied st=true.
Proof.
 intros H Acc K. unfold ResultRd.supplied. rewrite Acc. cbn [andb]. apply existsb_exists.
 destruct K as [K|[K|[K|[K|[K|[K|[]]]]]]].
 - exists 209438. split;[right;right;right;right;right;right;left;reflexivity|].
   pose proof (ReadRoute.bit_value _ _ _ _ (decode_eq d st H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia))) as Q.
   unfold LoadLogic.hit in Q. now rewrite Q,LoadHistory.canonical,<-K,Z.eqb_refl.
 - exists 209427. split;[right;right;right;right;right;left;reflexivity|].
   pose proof (ReadRoute.bit_value _ _ _ _ (decode_eq d st H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia))) as Q.
   unfold LoadLogic.hit in Q. now rewrite Q,LoadHistory.canonical,<-K,Z.eqb_refl.
 - exists 209426. split;[right;right;right;right;left;reflexivity|].
   pose proof (ReadRoute.bit_value _ _ _ _ (decode_eq d st H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia))) as Q.
   unfold LoadLogic.hit in Q. now rewrite Q,LoadHistory.canonical,<-K,Z.eqb_refl.
 - exists 209413. split;[right;right;right;left;reflexivity|].
   pose proof (ReadRoute.bit_value _ _ _ _ (decode_eq d st H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia))) as Q.
   unfold LoadLogic.hit in Q. now rewrite Q,LoadHistory.canonical,<-K,Z.eqb_refl.
 - exists 209404. split;[right;right;left;reflexivity|].
   pose proof (ReadRoute.bit_value _ _ _ _ (decode_eq d st H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia))) as Q.
   unfold LoadLogic.hit in Q. now rewrite Q,LoadHistory.canonical,<-K,Z.eqb_refl.
 - exists 209402. split;[right;left;reflexivity|].
   pose proof (ReadRoute.bit_value _ _ _ _ (decode_eq d st H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia))) as Q.
   unfold LoadLogic.hit in Q. now rewrite Q,LoadHistory.canonical,<-K,Z.eqb_refl.
Qed.
Definition picked st k (rest:option Result.datum) :=
 let yes:= Some (Result.Normal (Tap 74574 64 (Some 0) 820 348)) in
 let skip1:=if 4211=?k then if flag st 96088 then if flag st 98359 then yes else rest else rest else rest in
 let skip2:=if 8307=?k then if flag st 98697 then yes else skip1 else skip1 in
 let skip3:=if 12403=?k then if flag st 98697 then yes else skip2 else skip2 in
 let skip4:=if 20595=?k then if flag st 223394 then skip3 else if flag st 98359 then yes else skip3 else skip3 in
 let skip5:=if 24691=?k then if flag st 98697 then yes else skip4 else skip4 in
 if 28787=?k then if flag st 223326 then skip5 else yes else skip5.
Lemma succeeds st k rest : In k [4211;8307;12403;20595;24691;28787] ->
 selected st k=true -> flag st 98359=true ->
 picked st k rest<>None.
Proof.
 intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]] S N;
 cbn [picked selected Z.eqb Pos.eqb] in S |- *;
 try apply negb_true_iff in S;rewrite S,?N;discriminate.
Qed.
Lemma front st rest :
 RdLookup.lookup st (word st 209152) (firstn 6 RdPlan.rows ++ rest) =
 picked st (LoadHistory.key (word st 209152)) (RdLookup.lookup st (word st 209152) rest).
Proof. rewrite <-LoadHistory.canonical. reflexivity. Qed.
Lemma lookup st :
 RdLookup.source st (word st 209152)=picked st (LoadHistory.key (word st 209152))
   (RdLookup.lookup st (word st 209152) (skipn 6 RdPlan.rows)).
Proof. exact (front st (skipn 6 RdPlan.rows)). Qed.
Local Opaque RdLookup.lookup.
Lemma address init env s k :
 DutTrace.legal init env s (S k) -> let st:=fst(s(S k)) in let old:=fst(s k) in
 PhysicalGuard.active st -> CsrIrq.arbitration old st -> LdEnable.trap old=false ->
 CsrPathField.kind (word st 209152) ->
 GprAddr.rd st (word st 209152)=bitSlice (word st 209152) 7 12.
Proof.
 intros L st old A C N K.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (CsrPathDenied.normal _ _ H _ A C N) as [Acc V].
 destruct (CsrNormal.selectors _ _ _ H A C N) as [Ir Sy].
 unfold GprAddr.rd,ResultRd.trapped. rewrite Ir,Sy,Acc. cbn [orb].
 destruct (Z.eq_dec (bitSlice (word st 209152) 7 12) 0) as [->|B].
 - destruct (RdLookup.source _ _);reflexivity.
 - pose proof (proj1 (ResultRd.decode _ _ _ _ L A)) as Y. fold st in Y.
 rewrite (supplied _ _ H Acc K) in Y.
 assert (Q:word st 225341<>0) by (rewrite Y;exact B).
 rewrite lookup.
 pose proof (succeeds st _ (RdLookup.lookup st (word st 209152) (skipn 6 RdPlan.rows)) K
   (selected_code _ _ H K V) (nonzero _ _ H Q)) as T.
 destruct (picked _ _ _);[reflexivity|contradiction].
Qed.
End CsrPathMarkLookup.
