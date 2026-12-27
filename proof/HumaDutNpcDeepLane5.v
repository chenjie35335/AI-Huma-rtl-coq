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
Module NpcDeepLane5.
Import ReadZero NpcDeepGate ArbBus NpcDeepPacket.
Definition lane := Route (Path (L 17093 483 890) (L 52926 508 50) (L 52927 486 65) (L 52928 510 705) 81794 (L 52919 296 102) (L 53233 296 953) (L 53234 301 243) (L 53235 304 362) (L 53328 296 954) (L 53327 307 229) (L 52929 312 155) (L 52930 320 78) (L 52931 511 654) (L 329553 513 723) (L 236296 849 324) (L 53168 288 67) (L 52916 295 46) (L 52918 110 384) (L 57524 0 298) (L 57525 296 955))
    (L 52932 651 534) (L 53237 378 16) (L 236285 849 313) (L 329552 744 748)
    (Cat (Cat (Cat (Wire 32 (Tap 129711 32 None 502 828))
    (Wire 1 (Tap 129738 1 None 501 539)))
    (Cat (Wire 1 (Tap 129774 1 None 501 540))
    (Wire 32 (Tap 129825 32 None 501 130))))
    (Cat (Cat (Cat (Wire 7 (Tap 17093 165 (Some 158) 483 890))
    (Wire 32 (Tap 333493 32 None 650 794)))
    (Cat (Wire 32 (Tap 331706 32 None 650 812))
    (Zero 3)))
    (Cat (Cat (Wire 6 (Tap 17093 165 (Some 131) 483 890))
    (Wire 3 (Tap 17093 165 (Some 125) 483 890)))
    (Cat (Wire 82 (Tap 17093 165 (Some 38) 483 890))
    (Wire 26 (Tap 17093 165 (Some 0) 483 890))))))
    (Cat (Cat (Cat (Cat (Wire 32 (Tap 236286 32 None 849 314))
    (Wire 1 (Tap 236278 1 None 849 306)))
    (Cat (Wire 1 (Tap 236276 1 None 849 304))
    (Wire 32 (Tap 236277 32 None 849 305))))
    (Cat (Cat (Cat (Wire 7 (Tap 236271 7 None 849 299))
    (Wire 32 (Tap 236291 32 None 849 319)))
    (Cat (Wire 32 (Tap 236293 32 None 849 321))
    (Wire 1 (Tap 236272 1 None 849 300))))
    (Cat (Cat (Wire 1 (Tap 236273 1 None 849 301))
    (Wire 1 (Tap 236274 1 None 849 302)))
    (Cat (Wire 6 (Tap 236275 6 None 849 303))
    (Wire 1 (Tap 236282 1 None 849 310))))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236270 1 None 849 298))
    (Wire 1 (Tap 236289 1 None 849 317)))
    (Cat (Wire 1 (Tap 236290 1 None 849 318))
    (Wire 1 (Tap 236292 1 None 849 320))))
    (Cat (Cat (Wire 1 (Tap 236283 1 None 849 311))
    (Wire 3 (Tap 236279 3 None 849 307)))
    (Cat (Wire 7 (Tap 236280 7 None 849 308))
    (Wire 32 (Tap 236281 32 None 849 309)))))
    (Cat (Cat (Cat (Wire 5 (Tap 236268 5 None 849 296))
    (Wire 32 (Tap 236269 32 None 849 297)))
    (Cat (Wire 7 (Tap 236288 7 None 849 316))
    (Wire 6 (Tap 236295 6 None 849 323))))
    (Cat (Cat (Wire 1 (Tap 236294 1 None 849 322))
    (Wire 6 (Tap 236284 6 None 849 312)))
    (Cat (Wire 1 (Tap 236287 1 None 849 315))
    (Wire 5 (Tap 236285 5 None 849 313)))))))
    (Cat (Wire 199 (Tap 52932 257 (Some 58) 651 534))
    (Cat (Wire 32 (Tap 52933 32 None 743 668))
    (Wire 26 (Tap 52932 257 (Some 0) 651 534))))
    (Cat (Cat (Cat (Wire 1 (Tap 52919 1 None 296 102))
    (Wire 32 (Tap 56526 32 None 365 106)))
    (Cat (Zero 7)
    (Wire 7 (Tap 236271 7 None 849 299))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236270 1 None 849 298))
    (Wire 32 (Tap 52920 32 None 23 738)))
    (Cat (Wire 5 (Tap 236285 5 None 849 313))
    (Wire 7 (Tap 236288 7 None 849 316))))
    (Cat (Cat (Wire 1 (Tap 236287 1 None 849 315))
    (Zero 34))
    (Cat (Wire 5 (Tap 236268 5 None 849 296))
    (Wire 6 (Tap 236275 6 None 849 303)))))
    (Cat (Cat (Cat (Wire 32 (Tap 236286 32 None 849 314))
    (Wire 1 (Tap 236276 1 None 849 304)))
    (Cat (Wire 3 (Tap 236279 3 None 849 307))
    (Wire 5 (Tap 236280 7 (Some 2) 849 308))))
    (Cat (Cat (Wire 1 (Tap 236282 1 None 849 310))
    (Wire 6 (Tap 236295 6 None 849 323)))
    (Cat (Wire 1 (Tap 236294 1 None 849 322))
    (Wire 6 (Tap 236284 6 None 849 312)))))))
    (L 57521 380 10) (L 57522 380 11) (L 57523 381 435).
Lemma ok : checked_path lane.
Proof. vm_compute;repeat first [reflexivity|solve[left;reflexivity]|solve[right;reflexivity]|split|discriminate]. Qed.
End NpcDeepLane5.
