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
From Huma Require Import HumaDutMatchBank HumaDutMatchWrite.
Import MatchWrite.
Module MatchBlock3.
Definition block0 := [
  Cell (L 234360 847 1038) (L 275947 486 324) (L 275946 484 168) (L 366362 1 1758) (L 275945 483 108) (L 61971 482 2) (L 322219 475 292);
  Cell (L 234361 847 1039) (L 275552 486 356) (L 275550 484 200) (L 366284 1 1680) (L 275549 483 156) (L 65841 482 18) (L 322195 475 295);
  Cell (L 234362 847 1040) (L 275176 486 388) (L 275174 484 232) (L 366202 1 1598) (L 275173 483 204) (L 69770 482 34) (L 322171 475 298);
  Cell (L 234363 847 1041) (L 274763 486 420) (L 274762 484 264) (L 366122 1 1518) (L 274761 483 252) (L 73675 482 50) (L 322147 475 301);
  Cell (L 234238 847 916) (L 274367 486 452) (L 274366 484 296) (L 366048 1 1444) (L 274365 483 300) (L 77505 482 66) (L 322123 475 304);
  Cell (L 234239 847 917) (L 273991 486 484) (L 273990 484 328) (L 365988 1 1384) (L 273989 483 348) (L 81309 482 82) (L 322099 475 307);
  Cell (L 234240 847 918) (L 273553 486 516) (L 273552 484 360) (L 365905 1 1301) (L 273551 483 396) (L 85217 482 98) (L 322074 475 310);
  Cell (L 234241 847 919) (L 359939 486 549) (L 359938 484 393) (L 394966 14 793) (L 359937 483 445) (L 89117 482 114) (L 322050 475 313)].
Lemma checked0 : Forall MatchWrite.certified block0.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block1 := [
  Cell (L 234242 847 920) (L 275918 486 326) (L 275917 484 170) (L 366359 1 1755) (L 275916 483 111) (L 62211 482 3) (L 322219 475 292);
  Cell (L 234243 847 921) (L 275548 486 358) (L 275547 484 202) (L 366283 1 1679) (L 275546 483 159) (L 66091 482 19) (L 322195 475 295);
  Cell (L 234244 847 922) (L 275135 486 390) (L 275134 484 234) (L 366192 1 1588) (L 275133 483 207) (L 70016 482 35) (L 322171 475 298);
  Cell (L 234245 847 923) (L 274730 486 422) (L 274729 484 266) (L 366117 1 1513) (L 274728 483 255) (L 73919 482 51) (L 322147 475 301);
  Cell (L 234246 847 924) (L 274364 486 454) (L 274363 484 298) (L 366047 1 1443) (L 274362 483 303) (L 77739 482 67) (L 322123 475 304);
  Cell (L 234247 847 925) (L 273948 486 486) (L 273947 484 330) (L 365980 1 1376) (L 273945 483 351) (L 81553 482 83) (L 322099 475 307);
  Cell (L 234249 847 927) (L 273521 486 518) (L 273520 484 362) (L 365900 1 1296) (L 273518 483 399) (L 85461 482 99) (L 322074 475 310);
  Cell (L 234250 847 928) (L 359930 486 551) (L 359929 484 395) (L 394965 14 792) (L 359928 483 448) (L 89361 482 115) (L 322050 475 313)].
Lemma checked1 : Forall MatchWrite.certified block1.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block2 := [
  Cell (L 234251 847 929) (L 275915 486 328) (L 275914 484 172) (L 366358 1 1754) (L 275913 483 114) (L 62453 482 4) (L 322219 475 292);
  Cell (L 234252 847 930) (L 275508 486 360) (L 275507 484 204) (L 366273 1 1669) (L 275505 483 162) (L 66337 482 20) (L 322195 475 295);
  Cell (L 234253 847 931) (L 275102 486 392) (L 275101 484 236) (L 366185 1 1581) (L 275100 483 210) (L 70262 482 36) (L 322171 475 298);
  Cell (L 234254 847 932) (L 274727 486 424) (L 274726 484 268) (L 366116 1 1512) (L 274725 483 258) (L 74161 482 52) (L 322147 475 301);
  Cell (L 234255 847 933) (L 274325 486 456) (L 274324 484 300) (L 366039 1 1435) (L 274323 483 306) (L 77972 482 68) (L 322123 475 304);
  Cell (L 234256 847 934) (L 273915 486 488) (L 273914 484 332) (L 365973 1 1369) (L 273913 483 354) (L 81797 482 84) (L 322099 475 307);
  Cell (L 234257 847 935) (L 273515 486 520) (L 273514 484 364) (L 365899 1 1295) (L 273513 483 402) (L 85705 482 100) (L 322074 475 310);
  Cell (L 234258 847 936) (L 359909 486 553) (L 359908 484 397) (L 394960 14 787) (L 359907 483 451) (L 89605 482 116) (L 322050 475 313)].
Lemma checked2 : Forall MatchWrite.certified block2.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition block3 := [
  Cell (L 234260 847 938) (L 275878 486 330) (L 275877 484 174) (L 366350 1 1746) (L 275875 483 117) (L 62697 482 5) (L 322219 475 292);
  Cell (L 234261 847 939) (L 275474 486 362) (L 275473 484 206) (L 366266 1 1662) (L 275472 483 165) (L 66575 482 21) (L 322195 475 295);
  Cell (L 234262 847 940) (L 275099 486 394) (L 275097 484 238) (L 366183 1 1579) (L 275096 483 213) (L 70508 482 37) (L 322171 475 298);
  Cell (L 234263 847 941) (L 274689 486 426) (L 274688 484 270) (L 366107 1 1503) (L 274685 483 261) (L 74407 482 53) (L 322147 475 301);
  Cell (L 234264 847 942) (L 274294 486 458) (L 274293 484 302) (L 366036 1 1432) (L 274292 483 309) (L 78204 482 69) (L 322123 475 304);
  Cell (L 234265 847 943) (L 273911 486 490) (L 273910 484 334) (L 365972 1 1368) (L 273909 483 357) (L 82041 482 85) (L 322099 475 307);
  Cell (L 234266 847 944) (L 273474 486 522) (L 273473 484 366) (L 365891 1 1287) (L 273472 483 405) (L 85949 482 101) (L 322074 475 310);
  Cell (L 234267 847 945) (L 359906 486 555) (L 359905 484 399) (L 394959 14 786) (L 359904 483 454) (L 89867 482 117) (L 322050 475 313)].
Lemma checked3 : Forall MatchWrite.certified block3.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition rows := ((block0 ++ block1) ++ (block2 ++ block3))%list.
Lemma checked : Forall MatchWrite.certified rows.
Proof. unfold rows. rewrite !Forall_app. exact (conj (conj checked0 checked1) (conj checked2 checked3)). Qed.
Lemma layout st : ReadBank.words st MatchBank.g3 = map (old st) rows.
Proof. reflexivity. Qed.
End MatchBlock3.
