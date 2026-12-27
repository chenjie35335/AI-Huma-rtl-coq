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
Module NpcDeepLane14.
Import ReadZero NpcDeepGate ArbBus NpcDeepPacket.
Definition lane := Route (Path (L 31374 268 382) (L 53109 508 350) (L 53110 269 548) (L 53111 510 1005) 32 (L 53102 296 111) (L 53270 297 537) (L 53271 302 342) (L 53272 306 59) (L 53366 297 538) (L 53365 308 346) (L 53112 313 704) (L 53113 322 161) (L 53114 511 1034) (L 329276 514 101) (L 236557 849 585) (L 53168 288 67) (L 53099 295 55) (L 53101 110 393) (L 57623 0 322) (L 57624 297 539))
    (L 53115 651 543) (L 53273 308 345) (L 236546 849 574) (L 329275 744 757)
    (Cat (Zero 66)
    (Cat (Cat (Cat (Wire 7 (Tap 31374 165 (Some 158) 268 382))
    (Wire 32 (Tap 332341 32 None 650 803)))
    (Cat (Wire 32 (Tap 331042 32 None 650 821))
    (Zero 3)))
    (Cat (Cat (Wire 6 (Tap 31374 165 (Some 131) 268 382))
    (Wire 3 (Tap 31374 165 (Some 125) 268 382)))
    (Cat (Wire 82 (Tap 31374 165 (Some 38) 268 382))
    (Wire 26 (Tap 31374 165 (Some 0) 268 382))))))
    (Cat (Cat (Cat (Cat (Wire 32 (Tap 236547 32 None 849 575))
    (Wire 1 (Tap 236539 1 None 849 567)))
    (Cat (Wire 1 (Tap 236537 1 None 849 565))
    (Wire 32 (Tap 236538 32 None 849 566))))
    (Cat (Cat (Cat (Wire 7 (Tap 236532 7 None 849 560))
    (Wire 32 (Tap 236552 32 None 849 580)))
    (Cat (Wire 32 (Tap 236554 32 None 849 582))
    (Wire 1 (Tap 236533 1 None 849 561))))
    (Cat (Cat (Wire 1 (Tap 236534 1 None 849 562))
    (Wire 1 (Tap 236535 1 None 849 563)))
    (Cat (Wire 6 (Tap 236536 6 None 849 564))
    (Wire 1 (Tap 236543 1 None 849 571))))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236531 1 None 849 559))
    (Wire 1 (Tap 236550 1 None 849 578)))
    (Cat (Wire 1 (Tap 236551 1 None 849 579))
    (Wire 1 (Tap 236553 1 None 849 581))))
    (Cat (Cat (Wire 1 (Tap 236544 1 None 849 572))
    (Wire 3 (Tap 236540 3 None 849 568)))
    (Cat (Wire 7 (Tap 236541 7 None 849 569))
    (Wire 32 (Tap 236542 32 None 849 570)))))
    (Cat (Cat (Cat (Wire 5 (Tap 236529 5 None 849 557))
    (Wire 32 (Tap 236530 32 None 849 558)))
    (Cat (Wire 7 (Tap 236549 7 None 849 577))
    (Wire 6 (Tap 236556 6 None 849 584))))
    (Cat (Cat (Wire 1 (Tap 236555 1 None 849 583))
    (Wire 6 (Tap 236545 6 None 849 573)))
    (Cat (Wire 1 (Tap 236548 1 None 849 576))
    (Wire 5 (Tap 236546 5 None 849 574)))))))
    (Cat (Wire 199 (Tap 53115 257 (Some 58) 651 543))
    (Cat (Wire 32 (Tap 53116 32 None 743 677))
    (Wire 26 (Tap 53115 257 (Some 0) 651 543))))
    (Cat (Cat (Cat (Wire 1 (Tap 53102 1 None 296 111))
    (Wire 32 (Tap 324581 32 None 108 78)))
    (Cat (Zero 7)
    (Wire 7 (Tap 236532 7 None 849 560))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236531 1 None 849 559))
    (Wire 32 (Tap 53103 32 None 23 740)))
    (Cat (Wire 5 (Tap 236546 5 None 849 574))
    (Wire 7 (Tap 236549 7 None 849 577))))
    (Cat (Cat (Wire 1 (Tap 236548 1 None 849 576))
    (Zero 34))
    (Cat (Wire 5 (Tap 236529 5 None 849 557))
    (Wire 6 (Tap 236536 6 None 849 564)))))
    (Cat (Cat (Cat (Wire 32 (Tap 236547 32 None 849 575))
    (Wire 1 (Tap 236537 1 None 849 565)))
    (Cat (Wire 3 (Tap 236540 3 None 849 568))
    (Wire 5 (Tap 236541 7 (Some 2) 849 569))))
    (Cat (Cat (Wire 1 (Tap 236543 1 None 849 571))
    (Wire 6 (Tap 236556 6 None 849 584)))
    (Cat (Wire 1 (Tap 236555 1 None 849 583))
    (Wire 6 (Tap 236545 6 None 849 573)))))))
    (L 57620 313 574) (L 57621 313 575) (L 57622 322 32).
Lemma ok : checked_path lane.
Proof. vm_compute;repeat first [reflexivity|solve[left;reflexivity]|solve[right;reflexivity]|split|discriminate]. Qed.
End NpcDeepLane14.
