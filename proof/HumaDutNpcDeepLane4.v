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
Module NpcDeepLane4.
Import ReadZero NpcDeepGate ArbBus NpcDeepPacket.
Definition lane := Route (Path (L 16937 470 689) (L 52905 508 16) (L 52906 473 169) (L 52907 510 392) 81794 (L 52898 296 101) (L 53228 296 949) (L 53229 301 234) (L 53230 304 361) (L 53324 296 950) (L 53323 307 228) (L 52908 312 153) (L 52909 320 76) (L 52910 511 621) (L 329558 513 690) (L 236905 849 933) (L 53168 288 67) (L 52895 295 45) (L 52897 110 383) (L 57513 0 296) (L 57515 296 951))
    (L 52911 651 533) (L 53232 378 5) (L 236894 849 922) (L 329557 744 747)
    (Cat (Cat (Cat (Wire 32 (Tap 129565 32 None 486 158))
    (Wire 1 (Tap 129591 1 None 482 603)))
    (Cat (Wire 1 (Tap 129618 1 None 482 604))
    (Wire 32 (Tap 129657 32 None 481 722))))
    (Cat (Cat (Cat (Wire 7 (Tap 16937 165 (Some 158) 470 689))
    (Wire 32 (Tap 333542 32 None 650 793)))
    (Cat (Wire 32 (Tap 331762 32 None 650 811))
    (Zero 3)))
    (Cat (Cat (Wire 6 (Tap 16937 165 (Some 131) 470 689))
    (Wire 3 (Tap 16937 165 (Some 125) 470 689)))
    (Cat (Wire 82 (Tap 16937 165 (Some 38) 470 689))
    (Wire 26 (Tap 16937 165 (Some 0) 470 689))))))
    (Cat (Cat (Cat (Cat (Wire 32 (Tap 236895 32 None 849 923))
    (Wire 1 (Tap 236887 1 None 849 915)))
    (Cat (Wire 1 (Tap 236885 1 None 849 913))
    (Wire 32 (Tap 236886 32 None 849 914))))
    (Cat (Cat (Cat (Wire 7 (Tap 236880 7 None 849 908))
    (Wire 32 (Tap 236900 32 None 849 928)))
    (Cat (Wire 32 (Tap 236902 32 None 849 930))
    (Wire 1 (Tap 236881 1 None 849 909))))
    (Cat (Cat (Wire 1 (Tap 236882 1 None 849 910))
    (Wire 1 (Tap 236883 1 None 849 911)))
    (Cat (Wire 6 (Tap 236884 6 None 849 912))
    (Wire 1 (Tap 236891 1 None 849 919))))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236879 1 None 849 907))
    (Wire 1 (Tap 236898 1 None 849 926)))
    (Cat (Wire 1 (Tap 236899 1 None 849 927))
    (Wire 1 (Tap 236901 1 None 849 929))))
    (Cat (Cat (Wire 1 (Tap 236892 1 None 849 920))
    (Wire 3 (Tap 236888 3 None 849 916)))
    (Cat (Wire 7 (Tap 236889 7 None 849 917))
    (Wire 32 (Tap 236890 32 None 849 918)))))
    (Cat (Cat (Cat (Wire 5 (Tap 236877 5 None 849 905))
    (Wire 32 (Tap 236878 32 None 849 906)))
    (Cat (Wire 7 (Tap 236897 7 None 849 925))
    (Wire 6 (Tap 236904 6 None 849 932))))
    (Cat (Cat (Wire 1 (Tap 236903 1 None 849 931))
    (Wire 6 (Tap 236893 6 None 849 921)))
    (Cat (Wire 1 (Tap 236896 1 None 849 924))
    (Wire 5 (Tap 236894 5 None 849 922)))))))
    (Cat (Wire 199 (Tap 52911 257 (Some 58) 651 533))
    (Cat (Wire 32 (Tap 52912 32 None 743 667))
    (Wire 26 (Tap 52911 257 (Some 0) 651 533))))
    (Cat (Cat (Cat (Wire 1 (Tap 52898 1 None 296 101))
    (Wire 32 (Tap 56035 32 None 365 105)))
    (Cat (Zero 7)
    (Wire 7 (Tap 236880 7 None 849 908))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236879 1 None 849 907))
    (Wire 32 (Tap 52899 32 None 23 737)))
    (Cat (Wire 5 (Tap 236894 5 None 849 922))
    (Wire 7 (Tap 236897 7 None 849 925))))
    (Cat (Cat (Wire 1 (Tap 236896 1 None 849 924))
    (Zero 34))
    (Cat (Wire 5 (Tap 236877 5 None 849 905))
    (Wire 6 (Tap 236884 6 None 849 912)))))
    (Cat (Cat (Cat (Wire 32 (Tap 236895 32 None 849 923))
    (Wire 1 (Tap 236885 1 None 849 913)))
    (Cat (Wire 3 (Tap 236888 3 None 849 916))
    (Wire 5 (Tap 236889 7 (Some 2) 849 917))))
    (Cat (Cat (Wire 1 (Tap 236891 1 None 849 919))
    (Wire 6 (Tap 236904 6 None 849 932)))
    (Cat (Wire 1 (Tap 236903 1 None 849 931))
    (Wire 6 (Tap 236893 6 None 849 921)))))))
    (L 57510 379 192) (L 57511 379 193) (L 57512 381 304).
Lemma ok : checked_path lane.
Proof. vm_compute;repeat first [reflexivity|solve[left;reflexivity]|solve[right;reflexivity]|split|discriminate]. Qed.
End NpcDeepLane4.
