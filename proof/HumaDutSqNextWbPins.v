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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutSqNextPins.
Module SqNextWbPins.
Record wires := Port {
  bundle : pin; middle : pin; fallback : pin; fields : pin;
  b6 : pin; b5 : pin; done : pin; cmt : pin; b2 : pin; b1 : pin; b0 : pin }.
Definition ports := [
  Port (Pin 279161 816 232) (Pin 279160 815 647) (Pin 367161 2 288) (Pin 279159 815 349)
    (Pin 117939 814 209) (Pin 279191 811 168) (Pin 117842 478 65) (Pin 117794 388 257)
    (Pin 117936 534 140) (Pin 117937 621 1098) (Pin 117809 419 364);
  Port (Pin 279078 816 233) (Pin 279077 815 648) (Pin 367147 2 274) (Pin 279076 815 350)
    (Pin 118116 814 210) (Pin 279083 811 167) (Pin 118024 478 67) (Pin 117972 388 259)
    (Pin 118112 534 141) (Pin 118114 621 1099) (Pin 117988 419 361);
  Port (Pin 278851 816 234) (Pin 278850 815 649) (Pin 367046 2 173) (Pin 278849 815 351)
    (Pin 118297 814 211) (Pin 278885 811 166) (Pin 118201 478 69) (Pin 118151 388 261)
    (Pin 118294 534 142) (Pin 118295 621 1100) (Pin 118167 419 358);
  Port (Pin 278778 816 235) (Pin 278777 815 650) (Pin 367038 2 165) (Pin 278776 815 352)
    (Pin 118474 814 212) (Pin 278792 811 165) (Pin 118379 478 71) (Pin 118328 388 263)
    (Pin 118471 534 143) (Pin 118472 621 1101) (Pin 118343 419 355);
  Port (Pin 278710 816 236) (Pin 278709 815 651) (Pin 367029 2 156) (Pin 278708 815 353)
    (Pin 118650 814 213) (Pin 278719 811 164) (Pin 118559 478 73) (Pin 118508 388 265)
    (Pin 118647 534 144) (Pin 118648 621 1102) (Pin 118524 419 352);
  Port (Pin 278596 816 237) (Pin 278595 815 652) (Pin 367007 2 134) (Pin 278594 815 354)
    (Pin 118834 814 214) (Pin 278642 811 163) (Pin 118736 478 75) (Pin 118685 388 267)
    (Pin 118830 534 145) (Pin 118832 621 1103) (Pin 118700 419 349);
  Port (Pin 277791 816 238) (Pin 277789 815 653) (Pin 366659 1 2055) (Pin 277788 815 355)
    (Pin 119009 814 215) (Pin 278508 811 162) (Pin 118915 478 77) (Pin 118864 388 269)
    (Pin 119006 534 146) (Pin 119007 621 1104) (Pin 118880 419 346);
  Port (Pin 277708 816 239) (Pin 277706 815 654) (Pin 366646 1 2042) (Pin 277705 815 356)
    (Pin 119189 814 216) (Pin 277720 811 161) (Pin 119094 478 79) (Pin 119045 388 271)
    (Pin 119185 534 147) (Pin 119187 621 1105) (Pin 119061 419 343);
  Port (Pin 277624 816 240) (Pin 277623 815 655) (Pin 366634 1 2030) (Pin 277622 815 357)
    (Pin 119367 814 217) (Pin 277639 811 160) (Pin 119272 478 81) (Pin 119222 388 273)
    (Pin 119364 534 148) (Pin 119365 621 1106) (Pin 119237 419 340);
  Port (Pin 277545 816 241) (Pin 277544 815 656) (Pin 366622 1 2018) (Pin 277543 815 358)
    (Pin 119547 814 218) (Pin 277557 811 159) (Pin 119453 478 83) (Pin 119401 388 275)
    (Pin 119543 534 149) (Pin 119545 621 1107) (Pin 119417 419 337);
  Port (Pin 277445 816 242) (Pin 277444 815 657) (Pin 366601 1 1997) (Pin 277442 815 359)
    (Pin 119726 814 219) (Pin 277478 811 158) (Pin 119630 478 85) (Pin 119582 388 277)
    (Pin 119723 534 150) (Pin 119724 621 1108) (Pin 119597 419 334);
  Port (Pin 277359 816 243) (Pin 277358 815 658) (Pin 366583 1 1979) (Pin 277357 815 360)
    (Pin 119903 814 220) (Pin 277375 811 157) (Pin 119811 478 87) (Pin 119758 388 279)
    (Pin 119900 534 151) (Pin 119901 621 1109) (Pin 119774 419 331);
  Port (Pin 277270 816 244) (Pin 277268 815 659) (Pin 366562 1 1958) (Pin 277267 815 361)
    (Pin 120085 814 221) (Pin 277290 811 156) (Pin 119990 478 89) (Pin 119938 388 281)
    (Pin 120082 534 152) (Pin 120083 621 1110) (Pin 119954 419 328);
  Port (Pin 277187 816 245) (Pin 277186 815 660) (Pin 366546 1 1942) (Pin 277185 815 362)
    (Pin 120264 814 222) (Pin 277204 811 155) (Pin 120167 478 91) (Pin 120117 388 283)
    (Pin 120260 534 153) (Pin 120262 621 1111) (Pin 120132 419 325);
  Port (Pin 277109 816 246) (Pin 277108 815 661) (Pin 366532 1 1928) (Pin 277107 815 363)
    (Pin 120440 814 223) (Pin 277122 811 154) (Pin 120348 478 93) (Pin 120297 388 285)
    (Pin 120437 534 154) (Pin 120438 621 1112) (Pin 120313 419 322);
  Port (Pin 277036 816 247) (Pin 277035 815 662) (Pin 366522 1 1918) (Pin 277034 815 364)
    (Pin 120621 814 224) (Pin 277046 811 153) (Pin 120525 478 95) (Pin 120475 388 287)
    (Pin 120617 534 155) (Pin 120619 621 1113) (Pin 120491 419 319);
  Port (Pin 276930 816 248) (Pin 276929 815 663) (Pin 366497 1 1893) (Pin 276928 815 365)
    (Pin 120796 814 225) (Pin 276980 811 152) (Pin 120701 478 97) (Pin 120650 388 289)
    (Pin 120793 534 156) (Pin 120794 621 1114) (Pin 120666 419 316);
  Port (Pin 276859 816 249) (Pin 276857 815 664) (Pin 366487 1 1883) (Pin 276856 815 366)
    (Pin 120976 814 226) (Pin 276869 811 151) (Pin 120883 478 99) (Pin 120831 388 291)
    (Pin 120972 534 157) (Pin 120974 621 1115) (Pin 120847 419 313);
  Port (Pin 276779 816 250) (Pin 276778 815 665) (Pin 366475 1 1871) (Pin 276777 815 367)
    (Pin 121156 814 227) (Pin 276792 811 150) (Pin 121059 478 101) (Pin 121010 388 293)
    (Pin 121153 534 158) (Pin 121154 621 1116) (Pin 121025 419 310);
  Port (Pin 276703 816 251) (Pin 276702 815 666) (Pin 366465 1 1861) (Pin 276701 815 368)
    (Pin 121333 814 228) (Pin 276711 811 149) (Pin 121239 478 103) (Pin 121187 388 295)
    (Pin 121329 534 159) (Pin 121331 621 1117) (Pin 121203 419 307);
  Port (Pin 276613 816 252) (Pin 276612 815 667) (Pin 366446 1 1842) (Pin 276611 815 369)
    (Pin 121512 814 229) (Pin 276631 811 148) (Pin 121416 478 105) (Pin 121369 388 297)
    (Pin 121509 534 160) (Pin 121510 621 1118) (Pin 121384 419 304);
  Port (Pin 276421 816 253) (Pin 276420 815 668) (Pin 366423 1 1819) (Pin 276419 815 370)
    (Pin 121691 814 230) (Pin 276479 811 147) (Pin 121596 478 107) (Pin 121544 388 299)
    (Pin 121686 534 161) (Pin 121689 621 1119) (Pin 121560 419 301);
  Port (Pin 276251 816 254) (Pin 276250 815 669) (Pin 366404 1 1800) (Pin 276249 815 371)
    (Pin 121869 814 231) (Pin 276294 811 146) (Pin 121775 478 109) (Pin 121724 388 301)
    (Pin 121866 534 162) (Pin 121867 621 1120) (Pin 121740 419 298);
  Port (Pin 276115 816 255) (Pin 276114 815 670) (Pin 366388 1 1784) (Pin 276113 815 372)
    (Pin 122049 814 232) (Pin 276125 811 145) (Pin 121952 478 111) (Pin 121903 388 303)
    (Pin 122045 534 163) (Pin 122047 621 1121) (Pin 121918 419 295);
  Port (Pin 276047 816 256) (Pin 276046 815 671) (Pin 366377 1 1773) (Pin 276045 815 373)
    (Pin 122225 814 233) (Pin 276057 811 144) (Pin 122133 478 113) (Pin 122081 388 305)
    (Pin 122222 534 164) (Pin 122223 621 1122) (Pin 122097 419 292);
  Port (Pin 275979 816 257) (Pin 275978 815 672) (Pin 366367 1 1763) (Pin 275977 815 374)
    (Pin 122407 814 234) (Pin 275989 811 143) (Pin 122311 478 115) (Pin 122260 388 307)
    (Pin 122403 534 165) (Pin 122405 621 1123) (Pin 122276 419 289);
  Port (Pin 275912 816 258) (Pin 275911 815 673) (Pin 366357 1 1753) (Pin 275910 815 375)
    (Pin 122584 814 235) (Pin 275922 811 142) (Pin 122488 478 117) (Pin 122438 388 309)
    (Pin 122581 534 166) (Pin 122582 621 1124) (Pin 122453 419 286);
  Port (Pin 275840 816 259) (Pin 275839 815 674) (Pin 366343 1 1739) (Pin 275838 815 376)
    (Pin 122760 814 236) (Pin 275850 811 141) (Pin 122669 478 119) (Pin 122617 388 311)
    (Pin 122756 534 167) (Pin 122758 621 1125) (Pin 122633 419 283);
  Port (Pin 275767 816 260) (Pin 275766 815 675) (Pin 366328 1 1724) (Pin 275765 815 377)
    (Pin 122941 814 237) (Pin 275777 811 140) (Pin 122843 478 121) (Pin 122795 388 313)
    (Pin 122938 534 168) (Pin 122939 621 1126) (Pin 122810 419 280);
  Port (Pin 275694 816 261) (Pin 275693 815 676) (Pin 366313 1 1709) (Pin 275692 815 378)
    (Pin 123118 814 238) (Pin 275705 811 139) (Pin 123024 478 123) (Pin 122971 388 315)
    (Pin 123114 534 169) (Pin 123116 621 1127) (Pin 122988 419 277);
  Port (Pin 275619 816 262) (Pin 275618 815 677) (Pin 366298 1 1694) (Pin 275617 815 379)
    (Pin 123297 814 239) (Pin 275629 811 138) (Pin 123203 478 125) (Pin 123153 388 317)
    (Pin 123294 534 170) (Pin 123295 621 1128) (Pin 123170 419 274);
  Port (Pin 275545 816 263) (Pin 275543 815 678) (Pin 366281 1 1677) (Pin 275542 815 380)
    (Pin 123476 814 240) (Pin 275556 811 137) (Pin 123381 478 127) (Pin 123330 388 319)
    (Pin 123473 534 171) (Pin 123474 621 1129) (Pin 123345 419 271);
  Port (Pin 275468 816 264) (Pin 275467 815 679) (Pin 366264 1 1660) (Pin 275466 815 381)
    (Pin 123654 814 241) (Pin 275478 811 136) (Pin 123560 478 129) (Pin 123509 388 321)
    (Pin 123651 534 172) (Pin 123652 621 1130) (Pin 123525 419 268);
  Port (Pin 275395 816 265) (Pin 275394 815 680) (Pin 366249 1 1645) (Pin 275393 815 382)
    (Pin 123834 814 242) (Pin 275407 811 135) (Pin 123737 478 131) (Pin 123690 388 323)
    (Pin 123830 534 173) (Pin 123832 621 1131) (Pin 123704 419 265);
  Port (Pin 275318 816 266) (Pin 275317 815 681) (Pin 366231 1 1627) (Pin 275316 815 383)
    (Pin 124011 814 243) (Pin 275330 811 134) (Pin 123917 478 133) (Pin 123866 388 325)
    (Pin 124008 534 174) (Pin 124009 621 1132) (Pin 123882 419 262);
  Port (Pin 275248 816 267) (Pin 275247 815 682) (Pin 366219 1 1615) (Pin 275246 815 384)
    (Pin 124191 814 244) (Pin 275258 811 133) (Pin 124097 478 135) (Pin 124045 388 327)
    (Pin 124187 534 175) (Pin 124189 621 1133) (Pin 124061 419 259);
  Port (Pin 275172 816 268) (Pin 275171 815 683) (Pin 366201 1 1597) (Pin 275170 815 385)
    (Pin 124370 814 245) (Pin 275184 811 132) (Pin 124273 478 137) (Pin 124223 388 329)
    (Pin 124367 534 176) (Pin 124368 621 1134) (Pin 124239 419 256);
  Port (Pin 275095 816 269) (Pin 275094 815 684) (Pin 366182 1 1578) (Pin 275093 815 386)
    (Pin 124547 814 246) (Pin 275107 811 131) (Pin 124455 478 139) (Pin 124402 388 331)
    (Pin 124543 534 177) (Pin 124545 621 1135) (Pin 124418 419 253);
  Port (Pin 275024 816 270) (Pin 275023 815 685) (Pin 366171 1 1567) (Pin 275022 815 387)
    (Pin 124727 814 247) (Pin 275035 811 130) (Pin 124631 478 141) (Pin 124582 388 333)
    (Pin 124724 534 178) (Pin 124725 621 1136) (Pin 124598 419 250);
  Port (Pin 274947 816 271) (Pin 274946 815 686) (Pin 366157 1 1553) (Pin 274945 815 388)
    (Pin 124903 814 248) (Pin 274959 811 129) (Pin 124808 478 143) (Pin 124756 388 335)
    (Pin 124899 534 179) (Pin 124901 621 1137) (Pin 124772 419 247);
  Port (Pin 274875 816 272) (Pin 274874 815 687) (Pin 366144 1 1540) (Pin 274871 815 389)
    (Pin 125080 814 249) (Pin 274886 811 128) (Pin 124989 478 145) (Pin 124938 388 337)
    (Pin 125077 534 180) (Pin 125078 621 1138) (Pin 124954 419 244);
  Port (Pin 274800 816 273) (Pin 274797 815 688) (Pin 366129 1 1525) (Pin 274796 815 390)
    (Pin 125262 814 250) (Pin 274811 811 127) (Pin 125164 478 147) (Pin 125112 388 339)
    (Pin 125257 534 181) (Pin 125260 621 1139) (Pin 125128 419 241);
  Port (Pin 274724 816 274) (Pin 274723 815 689) (Pin 366115 1 1511) (Pin 274722 815 391)
    (Pin 125446 814 251) (Pin 274736 811 126) (Pin 125349 478 149) (Pin 125298 388 341)
    (Pin 125443 534 182) (Pin 125444 621 1140) (Pin 125314 419 238);
  Port (Pin 274652 816 275) (Pin 274651 815 690) (Pin 366101 1 1497) (Pin 274650 815 392)
    (Pin 125627 814 252) (Pin 274662 811 125) (Pin 125532 478 151) (Pin 125479 388 343)
    (Pin 125623 534 183) (Pin 125625 621 1141) (Pin 125496 419 235);
  Port (Pin 274579 816 276) (Pin 274578 815 691) (Pin 366086 1 1482) (Pin 274577 815 393)
    (Pin 125802 814 253) (Pin 274590 811 124) (Pin 125708 478 153) (Pin 125661 388 345)
    (Pin 125799 534 184) (Pin 125800 621 1142) (Pin 125675 419 232);
  Port (Pin 274505 816 277) (Pin 274504 815 692) (Pin 366070 1 1466) (Pin 274503 815 394)
    (Pin 125982 814 254) (Pin 274516 811 123) (Pin 125887 478 155) (Pin 125837 388 347)
    (Pin 125979 534 185) (Pin 125980 621 1143) (Pin 125852 419 229);
  Port (Pin 274433 816 278) (Pin 274431 815 693) (Pin 366057 1 1453) (Pin 274430 815 395)
    (Pin 126158 814 255) (Pin 274444 811 122) (Pin 126062 478 157) (Pin 126011 388 349)
    (Pin 126155 534 186) (Pin 126156 621 1144) (Pin 126027 419 226);
  Port (Pin 274361 816 279) (Pin 274360 815 694) (Pin 366046 1 1442) (Pin 274359 815 396)
    (Pin 126334 814 256) (Pin 274372 811 121) (Pin 126244 478 159) (Pin 126192 388 351)
    (Pin 126330 534 187) (Pin 126332 621 1145) (Pin 126208 419 223);
  Port (Pin 274288 816 280) (Pin 274287 815 695) (Pin 366034 1 1430) (Pin 274286 815 397)
    (Pin 126514 814 257) (Pin 274298 811 120) (Pin 126420 478 161) (Pin 126369 388 353)
    (Pin 126511 534 188) (Pin 126512 621 1146) (Pin 126385 419 220);
  Port (Pin 274214 816 281) (Pin 274213 815 696) (Pin 366022 1 1418) (Pin 274212 815 398)
    (Pin 126691 814 258) (Pin 274224 811 119) (Pin 126595 478 163) (Pin 126545 388 355)
    (Pin 126687 534 189) (Pin 126689 621 1147) (Pin 126562 419 217);
  Port (Pin 274140 816 282) (Pin 274139 815 697) (Pin 366010 1 1406) (Pin 274137 815 399)
    (Pin 126866 814 259) (Pin 274150 811 118) (Pin 126774 478 165) (Pin 126723 388 357)
    (Pin 126863 534 190) (Pin 126864 621 1148) (Pin 126739 419 214);
  Port (Pin 274065 816 283) (Pin 274063 815 698) (Pin 365998 1 1394) (Pin 274062 815 400)
    (Pin 127044 814 260) (Pin 274076 811 117) (Pin 126949 478 167) (Pin 126897 388 359)
    (Pin 127040 534 191) (Pin 127042 621 1149) (Pin 126913 419 211);
  Port (Pin 273988 816 284) (Pin 273983 815 699) (Pin 365987 1 1383) (Pin 273982 815 401)
    (Pin 127220 814 261) (Pin 274002 811 116) (Pin 127128 478 169) (Pin 127080 388 361)
    (Pin 127217 534 192) (Pin 127218 621 1150) (Pin 127095 419 208);
  Port (Pin 273908 816 285) (Pin 273907 815 700) (Pin 365971 1 1367) (Pin 273906 815 402)
    (Pin 127403 814 262) (Pin 273920 811 115) (Pin 127304 478 171) (Pin 127255 388 363)
    (Pin 127399 534 193) (Pin 127401 621 1151) (Pin 127270 419 205);
  Port (Pin 273833 816 286) (Pin 273832 815 701) (Pin 365955 1 1351) (Pin 273831 815 403)
    (Pin 127578 814 263) (Pin 273845 811 114) (Pin 127480 478 173) (Pin 127431 388 365)
    (Pin 127575 534 194) (Pin 127576 621 1152) (Pin 127445 419 202);
  Port (Pin 273756 816 287) (Pin 273755 815 702) (Pin 365938 1 1334) (Pin 273754 815 404)
    (Pin 127753 814 264) (Pin 273768 811 113) (Pin 127663 478 175) (Pin 127611 388 367)
    (Pin 127750 534 195) (Pin 127751 621 1153) (Pin 127627 419 199);
  Port (Pin 273679 816 288) (Pin 273678 815 703) (Pin 365922 1 1318) (Pin 273677 815 405)
    (Pin 127910 814 265) (Pin 273691 811 112) (Pin 127825 478 177) (Pin 127778 388 369)
    (Pin 127907 534 196) (Pin 127908 621 1154) (Pin 127793 419 196);
  Port (Pin 273589 816 289) (Pin 273588 815 704) (Pin 365912 1 1308) (Pin 273587 815 406)
    (Pin 128066 814 266) (Pin 273617 811 111) (Pin 127981 478 179) (Pin 127935 388 371)
    (Pin 128063 534 197) (Pin 128064 621 1155) (Pin 127949 419 193);
  Port (Pin 273512 816 290) (Pin 273511 815 705) (Pin 365898 1 1294) (Pin 273510 815 407)
    (Pin 128222 814 267) (Pin 273525 811 110) (Pin 128138 478 181) (Pin 128092 388 373)
    (Pin 128219 534 198) (Pin 128220 621 1156) (Pin 128106 419 190);
  Port (Pin 273427 816 291) (Pin 273426 815 706) (Pin 365886 1 1282) (Pin 273425 815 408)
    (Pin 128379 814 268) (Pin 273442 811 109) (Pin 128295 478 183) (Pin 128248 388 375)
    (Pin 128376 534 199) (Pin 128377 621 1157) (Pin 128262 419 187);
  Port (Pin 360162 816 292) (Pin 360161 815 707) (Pin 395005 14 832) (Pin 360160 815 409)
    (Pin 128536 814 269) (Pin 360173 811 172) (Pin 128450 478 185) (Pin 128404 388 377)
    (Pin 128533 534 200) (Pin 128534 621 1158) (Pin 128418 419 376);
  Port (Pin 360090 816 293) (Pin 360089 815 708) (Pin 394992 14 819) (Pin 360088 815 410)
    (Pin 128697 814 270) (Pin 360101 811 171) (Pin 128613 478 187) (Pin 128564 388 379)
    (Pin 128694 534 201) (Pin 128695 621 1159) (Pin 128580 419 373);
  Port (Pin 360015 816 294) (Pin 360014 815 709) (Pin 394976 14 803) (Pin 360013 815 411)
    (Pin 128868 814 271) (Pin 360027 811 170) (Pin 128776 478 189) (Pin 128726 388 381)
    (Pin 128865 534 202) (Pin 128866 622 0) (Pin 128741 419 370);
  Port (Pin 359927 816 295) (Pin 359926 816 0) (Pin 394964 14 791) (Pin 359925 815 412)
    (Pin 129046 814 272) (Pin 359944 811 169) (Pin 128951 478 191) (Pin 128900 388 383)
    (Pin 129043 534 203) (Pin 129044 622 1) (Pin 128916 419 367)].
Definition route q := nth (Z.to_nat q) ports (hd
  (let z := Pin 0 0 0 in Port z z z z z z z z z z z) ports).
Definition cache :=
  let b388 := bank 388 in
  let b419 := bank 419 in
  let b478 := bank 478 in
  let b534 := bank 534 in
  let b621 := bank 621 in
  let b622 := bank 622 in
  let b811 := bank 811 in
  let b814 := bank 814 in
  let b815 := bank 815 in
  let b816 := bank 816 in
  let b856 := bank 856 in
  let b857 := bank 857 in
  fun p n => nth_error (
    if Z.of_nat p =? 388 then b388 else
    if Z.of_nat p =? 419 then b419 else
    if Z.of_nat p =? 478 then b478 else
    if Z.of_nat p =? 534 then b534 else
    if Z.of_nat p =? 621 then b621 else
    if Z.of_nat p =? 622 then b622 else
    if Z.of_nat p =? 811 then b811 else
    if Z.of_nat p =? 814 then b814 else
    if Z.of_nat p =? 815 then b815 else
    if Z.of_nat p =? 816 then b816 else
    if Z.of_nat p =? 856 then b856 else
    if Z.of_nat p =? 857 then b857 else
    bank p) n.
Lemma cached p n : cache p n = row_at cells p n.
Proof.
  unfold cache. enough (forall p, nth_error (bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;lia end);apply T|]
    end. apply T. }
  clear p. intro p. unfold bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.
Definition go := Pin 282477 475 148.
Definition action q := slice go 64 q 1.
Definition stack t :=
  join 7 4 (join 3 2 (ref (b6 t)) (join 2 1 (ref (b5 t)) (ref (done t))))
    (join 4 2 (join 2 1 (ref (cmt t)) (ref (b2 t))) (join 2 1 (ref (b1 t)) (ref (b0 t)))).
Definition latch f q d o :=
  let a := old q d in
  id a = base q + d /\ member f a 1 /\ f (pg a) (ix a) =
  Some (RV.Eqn (id a) 1 true None (RV.resize 1 (slice (bundle (route q)) 7 o 1))).
Definition verified f q :=
  let t := route q in let u := port_at q in
  member f (b6 t) 1 /\ member f (b5 t) 1 /\ member f (b2 t) 1 /\
  member f (b1 t) 1 /\ member f (b0 t) 1 /\ member f (middle t) 7 /\
  member f (bundle t) 7 /\
  route_eq f (done t) 1 (VExprBinOp VBinBOr (ref (old q 23)) (action q)) /\
  route_eq f (cmt t) 1 (VExprBinOp VBinBOr (ref (old q 1)) (ref (SqNextPins.cm_go (SqNextPins.route q)))) /\
  route_eq f (fields t) 7 (VExprCond (ref (alloc u)) (RV.lit 7 0) (stack t)) /\
  route_eq f (middle t) 7 (VExprCond (node 2) (ref (fields t)) (ref (fallback t))) /\
  route_eq f (bundle t) 7 (VExprCond (node 2) (ref (middle t)) (RV.lit 7 0)) /\
  latch f q 23 4 /\ latch f q 1 3.
Definition tested ns := fold_right (fun n P => verified cache (Z.of_nat n) /\ P) True ns.
Lemma all_checked : tested (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
Lemma compatible (f g:nat -> nat -> option RV.equation) q :
  (forall p n, f p n = g p n) -> verified f q -> verified g q.
Proof.
  intros E C. unfold verified,latch,member,route_eq in C |- *.
  repeat rewrite E in C. exact C.
Qed.
Lemma valid q : 0 <= q < 64 -> verified (row_at cells) q.
Proof.
  intro Q.
  assert (C : verified cache q).
  { assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
    pose proof all_checked as K. revert N K. generalize (seq 0 64).
    induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
    - rewrite E,Z2Nat.id in P by lia. exact P.
    - now apply IH. }
  exact (compatible _ _ _ cached C).
Qed.
Definition xpin q := StqRead.routed_input (fallback (route q)).
Lemma fallback_ok q : 0<=q<64 -> xpin q.
Proof.
  intro Q. assert (C : fold_right (fun n P => xpin (Z.of_nat n) /\ P) True (seq 0 64)).
  { vm_compute. do 64 (split;[reflexivity|]). exact I. }
  assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
  revert N C. generalize (seq 0 64).
  induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
  - rewrite E,Z2Nat.id in P by lia. exact P.
  - now apply IH.
Qed.
End SqNextWbPins.
