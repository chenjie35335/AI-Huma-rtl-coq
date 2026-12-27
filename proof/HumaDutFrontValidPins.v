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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutFrontOccupied HumaDutMatchDecodeBus HumaDutResetPropagate HumaDutResetEval HumaDutResetZero HumaDutExDivTrace HumaDutExDivZero.
Module FrontValidPins.
Import ExDivZero Unique ResetZero ResetEval.
Definition locations:list (Z*list Z):=[
 (57,[316]);(64,[55]);(96,[131]);(105,[628]);(122,[240]);
 (124,[292;293;297;301;305;309;313;317;321]);
 (129,[827;831;835;839;843;847;851;855]);(131,[138]);(332,[2]);
 (338,[10;11;12;13;14;15;16]);(342,[35;36;37;38;39;40;41]);
 (345,[13;14;15;16;17;18]);(348,[13;21]);(359,[240]);(360,[183]);(866,[6])].
Definition raw:=mark Leaf 158776.
Definition fresh:list Z:=[173474;173475;173476;173477;173478;173479;173480;173481;173495;173498;173502;173505;173508;173511;173514].
Definition data:=fold_left mark fresh raw.
Definition lanes:list Z:=[173516;173526;173537;173547;173558;173568;173579;173589].
Definition hold:=mark (mark Leaf 158741) 260569.
Definition stage:=fold_left mark lanes Leaf.
Definition outs:list Z:=[108076;108082;276434].
Definition final:=fold_left mark outs stage.
Definition audit:=let db:=prepare locations in
 run db false raw fresh && run db false hold lanes &&
 run db false stage outs && test db final false true 260569 &&
 test db Leaf true false 276434 && test db (mark Leaf 276434) false true 260569.
Lemma certified : audit=true.
Proof. vm_compute. reflexivity. Qed.
End FrontValidPins.
