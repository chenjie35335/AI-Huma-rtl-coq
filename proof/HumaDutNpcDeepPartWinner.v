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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2 HumaDutExAluPath3
 HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits HumaDutExAluArb HumaDutCsrPathResult
 HumaDutExDivWin HumaDutExDivBus.
From Huma Require Import HumaDutNpcDeepPartChoice HumaDutNpcDeepPartHold HumaDutNpcDeepPartType HumaDutNpcDeepPartSlots.
From Huma Require Import HumaDutNpcDeepPartGate.
Module NpcDeepPartWinner.
Import ReadZero NpcDeepPartChoice NpcDeepGate NpcDeepPartSlots NpcDeepPartGate.
Definition blocks st a b:=flag st a=true -> flag st b=false.
Definition excludes st := blocks st 57471 57469 /\ blocks st 57482 57480 /\ blocks st 57493 57491 /\ blocks st 57504 57502.
Theorem all init env s j : DutTrace.legal init env s (S j) -> excludes (fst(s(S j))).
Proof.
 intro L. destruct (Frame.at_edge _ _ _ _ L) as [d H]. set (st:=fst(s(S j))) in *.
 unfold excludes,blocks. repeat split;intro E.
 - refine (quiet _ _ H (ReadZero.L 53201 380 774) (ReadZero.L 57467 382 262) (ReadZero.L 57468 382 263) (ReadZero.L 57469 383 1027)
      ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) _).
   change (nonbranch (NpcDeepPartChoice.tag st 53201)).
   destruct (flag st 56672) eqn:B.
   + rewrite (mul0 _ _ H B). unfold nonbranch. lia.
   + destruct (flag st 52753) eqn:A.
     * rewrite (alu0 _ _ H A B). exact (NpcDeepPartType.live _ _ _ _ _ L cert0 A).
     * destruct (flag st 52768) eqn:C.
       -- rewrite (csr _ _ H C A B). exact (NpcDeepPartType.live _ _ _ _ _ L cert1 C).
       -- exfalso. exact (triple _ _ H E C A B).
 - refine (quiet _ _ H (ReadZero.L 53210 379 185) (ReadZero.L 57478 380 780) (ReadZero.L 57479 380 781) (ReadZero.L 57480 383 333)
      ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) _).
   change (nonbranch (NpcDeepPartChoice.tag st 53210)).
   destruct (flag st 56811) eqn:B.
   + rewrite (div1 _ _ H B). unfold nonbranch. lia.
   + destruct (flag st 52804) eqn:A.
     * rewrite (alu1 _ _ H A B). exact (NpcDeepPartType.live _ _ _ _ _ L cert2 A).
     * exfalso. exact (pair _ _ H (ReadZero.L 52804 296 96) (ReadZero.L 56811 315 301) (ReadZero.L 53207 322 699) (ReadZero.L 57482 325 125) (ReadZero.L 57481 0 290)
        ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) E A B).
 - refine (quiet _ _ H (ReadZero.L 53218 379 186) (ReadZero.L 57489 381 37) (ReadZero.L 57490 381 38) (ReadZero.L 57491 383 464)
      ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) _).
   change (nonbranch (NpcDeepPartChoice.tag st 53218)).
   destruct (flag st 56756) eqn:B.
   + rewrite (mul2 _ _ H B). unfold nonbranch. lia.
   + destruct (flag st 52840) eqn:A.
     * rewrite (alu2 _ _ H A B). exact (NpcDeepPartType.live _ _ _ _ _ L cert3 A).
     * exfalso. exact (pair _ _ H (ReadZero.L 52840 296 98) (ReadZero.L 56756 339 154) (ReadZero.L 53215 343 5) (ReadZero.L 57493 346 54) (ReadZero.L 57492 0 292)
        ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) E A B).
 - refine (quiet _ _ H (ReadZero.L 53226 379 187) (ReadZero.L 57499 381 172) (ReadZero.L 57501 381 173) (ReadZero.L 57502 383 595)
      ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) _).
   change (nonbranch (NpcDeepPartChoice.tag st 53226)).
   destruct (flag st 56890) eqn:B.
   + rewrite (div3 _ _ H B). unfold nonbranch. lia.
   + destruct (flag st 52877) eqn:A.
     * rewrite (alu3 _ _ H A B). exact (NpcDeepPartType.live _ _ _ _ _ L cert4 A).
     * exfalso. exact (pair _ _ H (ReadZero.L 52877 296 100) (ReadZero.L 56890 315 304) (ReadZero.L 53223 322 703) (ReadZero.L 57504 325 148) (ReadZero.L 57503 0 294)
        ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) E A B).
Qed.
End NpcDeepPartWinner.
