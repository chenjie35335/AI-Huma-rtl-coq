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
Module NpcDeepLane13.
Import ReadZero NpcDeepGate ArbBus NpcDeepPacket.
Definition lane := Route (Path (L 31317 247 114) (L 53088 508 316) (L 53089 250 191) (L 53090 510 971) 32 (L 53081 296 110) (L 53266 297 401) (L 53267 302 201) (L 53268 305 481) (L 53362 297 402) (L 53361 308 212) (L 53091 313 444) (L 53092 320 417) (L 53093 511 984) (L 329292 514 51) (L 236528 849 556) (L 53168 288 67) (L 53078 295 54) (L 53080 110 392) (L 57612 0 320) (L 57613 297 403))
    (L 53094 651 542) (L 53269 308 211) (L 236517 849 545) (L 329291 744 756)
    (Cat (Zero 66)
    (Cat (Cat (Cat (Wire 7 (Tap 31317 165 (Some 158) 247 114))
    (Wire 32 (Tap 332423 32 None 650 802)))
    (Cat (Wire 32 (Tap 331090 32 None 650 820))
    (Zero 3)))
    (Cat (Cat (Wire 6 (Tap 31317 165 (Some 131) 247 114))
    (Wire 3 (Tap 31317 165 (Some 125) 247 114)))
    (Cat (Wire 82 (Tap 31317 165 (Some 38) 247 114))
    (Wire 26 (Tap 31317 165 (Some 0) 247 114))))))
    (Cat (Cat (Cat (Cat (Wire 32 (Tap 236518 32 None 849 546))
    (Wire 1 (Tap 236510 1 None 849 538)))
    (Cat (Wire 1 (Tap 236508 1 None 849 536))
    (Wire 32 (Tap 236509 32 None 849 537))))
    (Cat (Cat (Cat (Wire 7 (Tap 236503 7 None 849 531))
    (Wire 32 (Tap 236523 32 None 849 551)))
    (Cat (Wire 32 (Tap 236525 32 None 849 553))
    (Wire 1 (Tap 236504 1 None 849 532))))
    (Cat (Cat (Wire 1 (Tap 236505 1 None 849 533))
    (Wire 1 (Tap 236506 1 None 849 534)))
    (Cat (Wire 6 (Tap 236507 6 None 849 535))
    (Wire 1 (Tap 236514 1 None 849 542))))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236502 1 None 849 530))
    (Wire 1 (Tap 236521 1 None 849 549)))
    (Cat (Wire 1 (Tap 236522 1 None 849 550))
    (Wire 1 (Tap 236524 1 None 849 552))))
    (Cat (Cat (Wire 1 (Tap 236515 1 None 849 543))
    (Wire 3 (Tap 236511 3 None 849 539)))
    (Cat (Wire 7 (Tap 236512 7 None 849 540))
    (Wire 32 (Tap 236513 32 None 849 541)))))
    (Cat (Cat (Cat (Wire 5 (Tap 236500 5 None 849 528))
    (Wire 32 (Tap 236501 32 None 849 529)))
    (Cat (Wire 7 (Tap 236520 7 None 849 548))
    (Wire 6 (Tap 236527 6 None 849 555))))
    (Cat (Cat (Wire 1 (Tap 236526 1 None 849 554))
    (Wire 6 (Tap 236516 6 None 849 544)))
    (Cat (Wire 1 (Tap 236519 1 None 849 547))
    (Wire 5 (Tap 236517 5 None 849 545)))))))
    (Cat (Wire 199 (Tap 53094 257 (Some 58) 651 542))
    (Cat (Wire 32 (Tap 53095 32 None 743 676))
    (Wire 26 (Tap 53094 257 (Some 0) 651 542))))
    (Cat (Cat (Cat (Wire 1 (Tap 53081 1 None 296 110))
    (Wire 32 (Tap 324600 32 None 108 77)))
    (Cat (Zero 7)
    (Wire 7 (Tap 236503 7 None 849 531))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236502 1 None 849 530))
    (Wire 32 (Tap 53082 32 None 23 739)))
    (Cat (Wire 5 (Tap 236517 5 None 849 545))
    (Wire 7 (Tap 236520 7 None 849 548))))
    (Cat (Cat (Wire 1 (Tap 236519 1 None 849 547))
    (Zero 34))
    (Cat (Wire 5 (Tap 236500 5 None 849 528))
    (Wire 6 (Tap 236507 6 None 849 535)))))
    (Cat (Cat (Cat (Wire 32 (Tap 236518 32 None 849 546))
    (Wire 1 (Tap 236508 1 None 849 536)))
    (Cat (Wire 3 (Tap 236511 3 None 849 539))
    (Wire 5 (Tap 236512 7 (Some 2) 849 540))))
    (Cat (Cat (Wire 1 (Tap 236514 1 None 849 542))
    (Wire 6 (Tap 236527 6 None 849 555)))
    (Cat (Wire 1 (Tap 236526 1 None 849 554))
    (Wire 6 (Tap 236516 6 None 849 544)))))))
    (L 57609 313 314) (L 57610 313 315) (L 57611 320 288).
Lemma ok : checked_path lane.
Proof. vm_compute;repeat first [reflexivity|solve[left;reflexivity]|solve[right;reflexivity]|split|discriminate]. Qed.
End NpcDeepLane13.
