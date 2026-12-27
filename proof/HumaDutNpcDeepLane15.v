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
Module NpcDeepLane15.
Import ReadZero NpcDeepGate ArbBus NpcDeepPacket.
Definition lane := Route (Path (L 31431 285 98) (L 53130 508 383) (L 53131 287 82) (L 53132 510 1038) 32 (L 53123 296 112) (L 53275 297 673) (L 53276 302 415) (L 53277 306 132) (L 53370 297 674) (L 53369 308 348) (L 53133 313 836) (L 53134 322 292) (L 53135 511 1067) (L 329270 514 134) (L 236615 849 643) (L 53168 288 67) (L 53120 295 56) (L 53122 110 394) (L 57634 0 324) (L 57635 297 675))
    (L 53136 651 544) (L 53278 308 347) (L 236604 849 632) (L 329269 744 758)
    (Cat (Zero 66)
    (Cat (Cat (Cat (Wire 7 (Tap 31431 165 (Some 158) 285 98))
    (Wire 32 (Tap 332286 32 None 650 804)))
    (Cat (Wire 32 (Tap 330989 32 None 650 822))
    (Zero 3)))
    (Cat (Cat (Wire 6 (Tap 31431 165 (Some 131) 285 98))
    (Wire 3 (Tap 31431 165 (Some 125) 285 98)))
    (Cat (Wire 82 (Tap 31431 165 (Some 38) 285 98))
    (Wire 26 (Tap 31431 165 (Some 0) 285 98))))))
    (Cat (Cat (Cat (Cat (Wire 32 (Tap 236605 32 None 849 633))
    (Wire 1 (Tap 236597 1 None 849 625)))
    (Cat (Wire 1 (Tap 236595 1 None 849 623))
    (Wire 32 (Tap 236596 32 None 849 624))))
    (Cat (Cat (Cat (Wire 7 (Tap 236590 7 None 849 618))
    (Wire 32 (Tap 236610 32 None 849 638)))
    (Cat (Wire 32 (Tap 236612 32 None 849 640))
    (Wire 1 (Tap 236591 1 None 849 619))))
    (Cat (Cat (Wire 1 (Tap 236592 1 None 849 620))
    (Wire 1 (Tap 236593 1 None 849 621)))
    (Cat (Wire 6 (Tap 236594 6 None 849 622))
    (Wire 1 (Tap 236601 1 None 849 629))))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236589 1 None 849 617))
    (Wire 1 (Tap 236608 1 None 849 636)))
    (Cat (Wire 1 (Tap 236609 1 None 849 637))
    (Wire 1 (Tap 236611 1 None 849 639))))
    (Cat (Cat (Wire 1 (Tap 236602 1 None 849 630))
    (Wire 3 (Tap 236598 3 None 849 626)))
    (Cat (Wire 7 (Tap 236599 7 None 849 627))
    (Wire 32 (Tap 236600 32 None 849 628)))))
    (Cat (Cat (Cat (Wire 5 (Tap 236587 5 None 849 615))
    (Wire 32 (Tap 236588 32 None 849 616)))
    (Cat (Wire 7 (Tap 236607 7 None 849 635))
    (Wire 6 (Tap 236614 6 None 849 642))))
    (Cat (Cat (Wire 1 (Tap 236613 1 None 849 641))
    (Wire 6 (Tap 236603 6 None 849 631)))
    (Cat (Wire 1 (Tap 236606 1 None 849 634))
    (Wire 5 (Tap 236604 5 None 849 632)))))))
    (Cat (Wire 199 (Tap 53136 257 (Some 58) 651 544))
    (Cat (Wire 32 (Tap 53137 32 None 743 678))
    (Wire 26 (Tap 53136 257 (Some 0) 651 544))))
    (Cat (Cat (Cat (Wire 1 (Tap 53123 1 None 296 112))
    (Wire 32 (Tap 324557 32 None 108 79)))
    (Cat (Zero 7)
    (Wire 7 (Tap 236590 7 None 849 618))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236589 1 None 849 617))
    (Wire 32 (Tap 53124 32 None 23 741)))
    (Cat (Wire 5 (Tap 236604 5 None 849 632))
    (Wire 7 (Tap 236607 7 None 849 635))))
    (Cat (Cat (Wire 1 (Tap 236606 1 None 849 634))
    (Zero 34))
    (Cat (Wire 5 (Tap 236587 5 None 849 615))
    (Wire 6 (Tap 236594 6 None 849 622)))))
    (Cat (Cat (Cat (Wire 32 (Tap 236605 32 None 849 633))
    (Wire 1 (Tap 236595 1 None 849 623)))
    (Cat (Wire 3 (Tap 236598 3 None 849 626))
    (Wire 5 (Tap 236599 7 (Some 2) 849 627))))
    (Cat (Cat (Wire 1 (Tap 236601 1 None 849 629))
    (Wire 6 (Tap 236614 6 None 849 642)))
    (Cat (Wire 1 (Tap 236613 1 None 849 641))
    (Wire 6 (Tap 236603 6 None 849 631)))))))
    (L 57631 313 706) (L 57632 313 707) (L 57633 322 163).
Lemma ok : checked_path lane.
Proof. vm_compute;repeat first [reflexivity|solve[left;reflexivity]|solve[right;reflexivity]|split|discriminate]. Qed.
End NpcDeepLane15.
