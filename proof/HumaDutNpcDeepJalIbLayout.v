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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqStop NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqInstr HumaDutMatchFtqEdge HumaDutMatchFtqMask.
From Huma Require Import HumaDutNpcDeepJalIbFire HumaDutMatchPipe HumaDutMatchLatch HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry HumaDutRobFlags HumaDutWbRobReflect.
Import NpcDeepJalIbFire NpcDeepJalIbEntry WbRobReflect.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbArray HumaDutNpcDeepJalIbRead.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.
Module NpcDeepJalIbLayout.
Definition latches:=[(L 332270 391 761);(L 332269 391 762);(L 332268 391 763);(L 332267 391 764);(L 332266 391 765);(L 332265 391 766);(L 332264 391 767);(L 332263 391 768);(L 332262 391 769);(L 332260 391 770);(L 332259 391 771);(L 332258 391 772);(L 332257 391 773);(L 332256 391 774);(L 332255 391 775);(L 332254 391 776);(L 332253 391 777);(L 332252 391 778);(L 332251 391 779);(L 332249 391 780);(L 332248 391 781);(L 332247 391 782);(L 332246 391 783);(L 332245 391 784);(L 332244 391 785);(L 332243 391 786);(L 332242 391 787);(L 332241 391 788);(L 332240 391 789);(L 332238 391 790);(L 332237 391 791);(L 332236 391 792);(L 332235 391 793);(L 332234 391 794);(L 332233 391 795);(L 332232 391 796);(L 332231 391 797);(L 332230 391 798);(L 332229 391 799);(L 332227 391 800);(L 332226 391 801);(L 332225 391 802);(L 332224 391 803);(L 332223 391 804);(L 332222 391 805);(L 332221 391 806);(L 332220 391 807);(L 332219 391 808);(L 332218 391 809);(L 332216 391 810);(L 332215 391 811);(L 332214 391 812);(L 332213 391 813);(L 332212 391 814);(L 332211 391 815);(L 332210 391 816);(L 332209 391 817);(L 332208 391 818);(L 332207 391 819);(L 332205 391 820);(L 332204 391 821);(L 332203 391 822);(L 332202 391 823);(L 332201 391 824)].
Definition enables:=[(L 109632 365 337);(L 109888 366 1);(L 110155 366 10);(L 110409 366 19);(L 110672 366 28);(L 110929 366 37);(L 111188 366 46);(L 111449 366 55);(L 111709 366 64);(L 111969 367 6);(L 112233 367 15);(L 112491 367 24);(L 112747 367 33);(L 113012 367 42);(L 113265 367 51);(L 113529 367 60);(L 113786 368 3);(L 114047 368 12);(L 114268 368 21);(L 114482 368 30);(L 114516 368 39);(L 114695 368 48);(L 115007 368 57);(L 115310 368 66);(L 115613 369 8);(L 115915 369 17);(L 116133 369 26);(L 116330 369 35);(L 116526 369 44);(L 116723 369 53);(L 116917 369 62);(L 117114 370 5);(L 117330 370 14);(L 117526 370 23);(L 117661 370 32);(L 117806 370 41);(L 118091 370 50);(L 118326 370 59);(L 118598 371 2);(L 118837 371 11);(L 119108 371 20);(L 119371 371 29);(L 119612 371 38);(L 119886 371 47);(L 120118 371 56);(L 120403 371 65);(L 120639 372 7);(L 120913 372 16);(L 121159 372 25);(L 121417 372 34);(L 121688 372 43);(L 121919 372 52);(L 122202 372 61);(L 122436 373 4);(L 122712 373 13);(L 122946 373 22);(L 123221 373 31);(L 123479 373 40);(L 123723 373 49);(L 123996 373 58);(L 124227 374 1);(L 124515 374 10);(L 124749 374 19);(L 125022 374 28)].
Definition latch i:=nth i latches (L 0 0 0).
Definition enable i:=nth i enables (L 0 0 0).
Definition base i:=NpcDeepJalIbArray.base (Z.of_nat i).
Definition element i a:=L (base i+a) 858 (Z.to_nat (base i+a-249543)).
Definition tap_at i a w:=Tap (base i+a) w None 858 (Z.to_nat (base i+a-249543)).
Definition sample i a:=Tap (id (latch i)) 43 (Some a) (ReadZero.page (latch i)) (idx (latch i)).
Definition stored i:=Cat (Pin 32 (tap_at i 3 32))
 (Cat (Cat (Pin 1 (tap_at i 4 1)) (Pin 6 (tap_at i 0 6))) (Cat (Pin 3 (tap_at i 2 3)) (Pin 1 (tap_at i 1 1)))).
Definition driver i:=VExprCond (op (enable i)) (node (port i)) (expr (stored i)).
Definition ff (f:WbRobMask.lookup_fn) i a w o :=
 let l:=element i a in
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k u true None x) => (k=?id l) && (u=?w) && same x (RV.resize w (tap_expr w (sample i o)))
 | _=>false end.
Definition pages:=[858;391;389;373;374;365;366;367;368;369;370;371;372]%nat.
Definition check f i:=drives_b f (latch i) 43 (driver i) && shape_b f (enable i) 1 &&
 shape_b f (top (route i)) 43 &&
 shape_b f (element i 4) 1 && shape_b f (element i 1) 1 &&
 ff f i 3 32 11 && ff f i 0 6 4 && ff f i 2 3 1.
Lemma pins:(let f:=WbRobMask.cache pages in forallb (check f) (seq 0 64))=true.
Proof. vm_compute;reflexivity. Qed.
End NpcDeepJalIbLayout.
