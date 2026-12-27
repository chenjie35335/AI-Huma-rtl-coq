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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul .
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldFirst HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldSlice HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutGprIqLayout HumaDutStqDataReg HumaDutStqFastTypeQBHeldDest HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQBHeldLaunch HumaDutStqFastTypeQBHeldRegister HumaDutExAluArb HumaDutExAluWinner HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2 HumaDutExAluPath3 HumaDutExAluPath4 HumaDutExAluPath5.

From Huma Require Import HumaDutStqFastTypeQBHeldSelectAlu HumaDutStqFastTypeQBHeldRelay.
Module StqFastTypeQBHeldGap.
Import StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldRelay.
Section Pins.
Variables d st:State.
Hypothesis H:observed d st.
Lemma denied x y z r w e :
 drives x 1 (la (op y) (op z)) -> atwidth y 1 ->
 drives z 1 (VExprUniOp VUniNot (op r)) -> atwidth w 1 ->
 drives r 1 (VExprBinOp VBinLOr (op w) e) ->
 flag st (id x)=true ->
 (flag st (id y)=true -> ev d st e=value 1 1) -> False.
Proof.
 intros X Y Z W R T C.
 destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ X Y (width_of _ _ _ Z) T) as [P Q].
 specialize (C P). pose proof (tap_bit _ _ H _ _ _ W) as A.
 assert (B:PhysicalGuard.read d st (id r) true).
 { apply (compute _ _ H _ _ _ _ _ _ R). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in C. rewrite C. unfold op,node. cbn [evalExpr]. unfold PhysicalGuard.read in A. rewrite A.
   destruct (flag st (id w));reflexivity. }
 assert (F:PhysicalGuard.read d st (id z) false).
 { apply (compute _ _ H _ _ _ _ _ _ Z). unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in B. rewrite B. reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ F) in Q. discriminate.
Qed.
Definition available u := match u with
 | O => flag st 56672=false
 | _ => selected st u end.
Lemma free u : (u<6)%nat -> flag st (held u)=true -> ~available u.
Proof.
 intros U T S. destruct u as [|[|[|[|[|[|u]]]]]];try lia.
 - refine (denied (L 52758 356 149) (L 52753 296 93) (L 52757 355 258) (L 53292 352 181) (L 53293 296 933) (ExMulMask.gate 53194 1)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;auto) T _). intro M.
   pose proof (proj1 (ExAluArb.grant0 _ _ H M S)) as P.
   unfold ev,ExMulMask.gate,node. cbn [evalExpr]. unfold rd in P. cbn [id] in P. rewrite P. reflexivity.
 - refine (denied (L 52815 343 6) (L 52804 296 96) (L 52814 339 155) (L 53304 333 395) (L 53305 296 941) (ExMulMask.gate 53206 1)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;auto) T _). intro M.
  destruct (ExAluArb.grant _ _ H (L 52804 296 96) (L 56811 315 301) (L 53204 322 698) (L 53205 325 124) (L 53206 329 394) (L 53207 322 699)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M S) as [P B].
   unfold ev,ExMulMask.gate,node. cbn [evalExpr]. unfold rd in P. cbn [id] in P. rewrite P. reflexivity.
 - refine (denied (L 52851 356 154) (L 52840 296 98) (L 52850 355 263) (L 53311 352 185) (L 53312 296 944) (ExMulMask.gate 53214 1)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;auto) T _). intro M.
  destruct (ExAluArb.grant _ _ H (L 52840 296 98) (L 56756 339 154) (L 53211 343 4) (L 53213 346 53) (L 53214 348 232) (L 53215 343 5)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M S) as [P B].
   unfold ev,ExMulMask.gate,node. cbn [evalExpr]. unfold rd in P. cbn [id] in P. rewrite P. reflexivity.
 - refine (denied (L 52888 343 11) (L 52877 296 100) (L 52887 339 160) (L 53319 334 1) (L 53320 296 947) (ExMulMask.gate 53222 1)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;auto) T _). intro M.
  destruct (ExAluArb.grant _ _ H (L 52877 296 100) (L 56890 315 304) (L 53219 322 702) (L 53220 325 147) (L 53222 329 415) (L 53223 322 703)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M S) as [P B].
   unfold ev,ExMulMask.gate,node. cbn [evalExpr]. unfold rd in P. cbn [id] in P. rewrite P. reflexivity.
 - refine (denied (L 52909 320 76) (L 52898 296 101) (L 52908 312 153) (L 53323 307 228) (L 53324 296 950) (node 53230)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;auto) T _). intro M.
   exact (ExAluWinner.permit _ _ H (L 52898 296 101) (L 53228 296 949) (L 53229 301 234) (L 53230 304 361) ltac:(vm_compute;repeat constructor) M).
 - refine (denied (L 52930 320 78) (L 52919 296 102) (L 52929 312 155) (L 53327 307 229) (L 53328 296 954) (node 53235)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;auto) T _). intro M.
   exact (ExAluWinner.permit _ _ H (L 52919 296 102) (L 53233 296 953) (L 53234 301 243) (L 53235 304 362) ltac:(vm_compute;repeat constructor) M).
Qed.
Lemma exclude u : (u<6)%nat -> flag st (held u)=true -> ~selected st u.
Proof.
 intros U T P. apply (free _ U T). destruct u;[exact (proj1 P)|exact P].
Qed.
End Pins.
Theorem blocked init env s j n u k p :
 DutTrace.legal init env s j -> (u<6)%nat -> prior s j n u k ->
 (k<p<j)%nat -> ~done (fst(s p)) u.
Proof.
 intros L U (_&_&_&_&F&_) B [_ D].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 exact (exclude _ _ H _ U (proj2 (F p B)) D).
Qed.
End StqFastTypeQBHeldGap.
