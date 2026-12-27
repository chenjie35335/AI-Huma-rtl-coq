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
From Huma Require Import HumaDutExAluGpr HumaDutExAluCore HumaDutExMulPermit HumaDutExAluDecode
 HumaDutExAluRows3 HumaDutExAluUnit3 HumaDutExAluPath3 HumaDutExAluTrace3 HumaDutExAluDecoder3.
Module ExAluExecute3.
Import StatusBits ExAluGpr ExMulProducer ExMulRetire.
Theorem trace3 start env snapshots j k c n :
  DutTrace.legal start env snapshots (S k) ->
  let st := fst (snapshots j) in let wb:=fst (snapshots (S j)) in
  let commit := fst (snapshots (S k)) in let i := Slots.slot (env (S k)) in
  flag st 52877=true -> flag st 56890=false -> word st 236850=1 ->
  flag st 53563=false -> flag st PhysicalGuard.running=true -> flag wb PhysicalGuard.running=true ->
  word st 236859=ExAlu.code c -> word st 236860=ExAlu.funct7 c -> word st 236865=1 ->
  word st 236863=0 -> word st 236872=0 -> flag st 236870=false ->
  unique st (word st 236851) lane3 ->
  retained env snapshots (S j) k (word st 236851) ->
  ExAlu.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit (word st 236871) (word st 236873) -> (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
Proof.
  intros L st wb commit i M N W F R A F3 F7 Op Iw Imm Pc U T E O Z.
  pose proof (proj1 T) as B.
  destruct (Frame.at_edge _ _ _ _ (earlier _ _ _ _ j L ltac:(lia))) as [d H].
  pose proof (ExAluDecoder3.decoded d st c H
    (conj (conj F3 (conj F7 (conj Op (conj Iw Imm)))) Pc)) as C.
  exact (ExAluTrace3.trace3 _ _ _ _ _ c n L M N W F R A C U T E O Z).
Qed.
End ExAluExecute3.
