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

From Huma Require Import HumaDutStqFastTypeQBHeldStage.
Module StqFastTypeQBHeldUnit0.
Import ExMulMask.
Definition port:=ExAluEnable.Port (ReadZero.L 16304 395 28) (ReadZero.L 52775 507 242) (ReadZero.L 52740 402 350) (ReadZero.L 52741 509 439) (ReadZero.L 52743 378 21) (ReadZero.L 52744 511 479) (ReadZero.L 329610 513 550) (ReadZero.L 236267 849 295) (ReadZero.L 52733 100 104) (ReadZero.L 52734 105 894) (ReadZero.L 52735 295 36) (ReadZero.L 52737 110 374) (ReadZero.L 52738 296 92).
Definition path:=ExMulDispatch.Path (ReadZero.L 52745 651 524) (ReadZero.L 52746 743 658) (ReadZero.L 329609 744 738) (ReadZero.L 236242 849 270) (ReadZero.L 236262 849 290) (ReadZero.L 236264 849 292) (ReadZero.L 236250 849 278) (ReadZero.L 236254 849 282).
Definition fresh:=(Cat (Cat (Cat (pin 129207 419 811 32) (pin 129211 416 424 1)) (Cat (pin 129221 416 425 1) (pin 129231 415 30 32))) (Cat (Cat (Cat (sub 16304 395 28 165 158 7) (pin 333944 650 789 32)) (Cat (pin 332044 650 807 32) (Lit 3 0))) (Cat (Cat (sub 16304 395 28 165 131 6) (sub 16304 395 28 165 125 3)) (Cat (sub 16304 395 28 165 38 82) (sub 16304 395 28 165 0 26))))).
Definition old:=(Cat (Cat (Cat (Cat (pin 236257 849 285 32) (pin 236249 849 277 1)) (Cat (pin 236247 849 275 1) (pin 236248 849 276 32))) (Cat (Cat (Cat (pin 236242 849 270 7) (pin 236262 849 290 32)) (Cat (pin 236264 849 292 32) (pin 236243 849 271 1))) (Cat (Cat (pin 236244 849 272 1) (pin 236245 849 273 1)) (Cat (pin 236246 849 274 6) (pin 236253 849 281 1))))) (Cat (Cat (Cat (Cat (pin 236241 849 269 1) (pin 236260 849 288 1)) (Cat (pin 236261 849 289 1) (pin 236263 849 291 1))) (Cat (Cat (pin 236254 849 282 1) (pin 236250 849 278 3)) (Cat (pin 236251 849 279 7) (pin 236252 849 280 32)))) (Cat (Cat (Cat (pin 236239 849 267 5) (pin 236240 849 268 32)) (Cat (pin 236259 849 287 7) (pin 236266 849 294 6))) (Cat (Cat (pin 236265 849 293 1) (pin 236255 849 283 6)) (Cat (pin 236258 849 286 1) (pin 236256 849 284 5)))))).
Lemma wired:StqFastTypeQBHeldStage.circuit 0 port path fresh old (ReadZero.L 236259 849 287) (ReadZero.L 52742 365 111).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma launch init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> flag (fst(s j)) 52738=true ->
 exists k,(0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit 0)=true /\
 word (fst(s j)) 236259=CsrPathRowIssue.tag (fst(s k)) 0 /\
 word (fst(s j)) 236242=StqFastTypeQBHeldDest.dest (fst(s k)) 0 /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
Proof.
 intros L J E. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBHeldStage.launch _ _ _ _ _ _ _ _ _ _ _ L J wired
    (StqFastTypeQBHeldStage.live _ _ _ H (proj1 wired) E)) as (k&K&F&A&B&R&_).
 exists k. exact (conj K (conj F (conj A (conj B R)))).
Qed.
End StqFastTypeQBHeldUnit0.
