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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutReadLanes HumaDutLoadCore.
Module StqDataArch.
Import Bus ReadZero PrfPort.
Record entry := Entry { cell : link; mask : link; port_at : port }.
Definition entries := [
  Entry (L 234175 847%nat 853%nat) (L 358483 116%nat 398%nat) (Port (L 256545 863%nat 463%nat) (L 173900 15%nat 127%nat) (L 173901 15%nat 128%nat) (L 173902 64%nat 79%nat) (L 173903 64%nat 80%nat) (L 173904 102%nat 77%nat) (L 173905 106%nat 182%nat) (L 173906 110%nat 479%nat) (L 364060 0%nat 1738%nat) (L 364061 0%nat 1739%nat));
  Entry (L 234186 847%nat 864%nat) (L 358040 116%nat 399%nat) (Port (L 256556 863%nat 474%nat) (L 173927 15%nat 129%nat) (L 173928 15%nat 130%nat) (L 173929 64%nat 81%nat) (L 173930 64%nat 82%nat) (L 173931 102%nat 78%nat) (L 173932 106%nat 183%nat) (L 173933 110%nat 480%nat) (L 364062 0%nat 1740%nat) (L 364063 0%nat 1741%nat));
  Entry (L 234189 847%nat 867%nat) (L 357632 116%nat 400%nat) (Port (L 256560 863%nat 478%nat) (L 173953 15%nat 131%nat) (L 173954 15%nat 132%nat) (L 173955 64%nat 83%nat) (L 173956 65%nat 0%nat) (L 173957 102%nat 79%nat) (L 173958 106%nat 184%nat) (L 173959 110%nat 481%nat) (L 364064 0%nat 1742%nat) (L 364065 0%nat 1743%nat));
  Entry (L 234190 847%nat 868%nat) (L 357200 116%nat 401%nat) (Port (L 256561 863%nat 479%nat) (L 173980 15%nat 133%nat) (L 173981 15%nat 134%nat) (L 173982 65%nat 1%nat) (L 173983 65%nat 2%nat) (L 173984 102%nat 80%nat) (L 173985 106%nat 185%nat) (L 173986 110%nat 482%nat) (L 364066 0%nat 1744%nat) (L 364067 0%nat 1745%nat));
  Entry (L 234191 847%nat 869%nat) (L 356786 116%nat 402%nat) (Port (L 256562 863%nat 480%nat) (L 174007 15%nat 135%nat) (L 174008 15%nat 136%nat) (L 174009 65%nat 3%nat) (L 174010 65%nat 4%nat) (L 174011 102%nat 81%nat) (L 174012 106%nat 186%nat) (L 174014 110%nat 483%nat) (L 364068 0%nat 1746%nat) (L 364069 0%nat 1747%nat));
  Entry (L 234192 847%nat 870%nat) (L 356337 116%nat 403%nat) (Port (L 256563 863%nat 481%nat) (L 174034 15%nat 137%nat) (L 174035 15%nat 138%nat) (L 174036 65%nat 5%nat) (L 174037 65%nat 6%nat) (L 174038 102%nat 82%nat) (L 174040 106%nat 187%nat) (L 174041 110%nat 484%nat) (L 364070 0%nat 1748%nat) (L 364071 0%nat 1749%nat));
  Entry (L 234193 847%nat 871%nat) (L 355887 116%nat 404%nat) (Port (L 256564 863%nat 482%nat) (L 174061 15%nat 139%nat) (L 174062 15%nat 140%nat) (L 174063 65%nat 7%nat) (L 174064 65%nat 8%nat) (L 174065 102%nat 83%nat) (L 174066 106%nat 188%nat) (L 174067 110%nat 485%nat) (L 364072 0%nat 1750%nat) (L 364073 0%nat 1751%nat));
  Entry (L 234194 847%nat 872%nat) (L 355437 116%nat 405%nat) (Port (L 256565 863%nat 483%nat) (L 174088 15%nat 141%nat) (L 174089 15%nat 142%nat) (L 174090 65%nat 9%nat) (L 174093 65%nat 10%nat) (L 174094 102%nat 84%nat) (L 174095 106%nat 189%nat) (L 174096 110%nat 486%nat) (L 364074 0%nat 1752%nat) (L 364075 0%nat 1753%nat));
  Entry (L 234195 847%nat 873%nat) (L 354983 116%nat 406%nat) (Port (L 256566 863%nat 484%nat) (L 174114 15%nat 143%nat) (L 174115 15%nat 144%nat) (L 174117 65%nat 11%nat) (L 174118 65%nat 12%nat) (L 174119 102%nat 85%nat) (L 174120 106%nat 190%nat) (L 174121 110%nat 487%nat) (L 364076 0%nat 1754%nat) (L 364077 0%nat 1755%nat));
  Entry (L 234165 847%nat 843%nat) (L 354533 116%nat 407%nat) (Port (L 256535 863%nat 453%nat) (L 174140 15%nat 145%nat) (L 174142 15%nat 146%nat) (L 174143 65%nat 13%nat) (L 174144 65%nat 14%nat) (L 174145 102%nat 86%nat) (L 174146 106%nat 191%nat) (L 174147 110%nat 488%nat) (L 364078 0%nat 1756%nat) (L 364079 0%nat 1757%nat));
  Entry (L 234166 847%nat 844%nat) (L 354095 116%nat 408%nat) (Port (L 256536 863%nat 454%nat) (L 174166 15%nat 147%nat) (L 174168 15%nat 148%nat) (L 174169 65%nat 15%nat) (L 174170 65%nat 16%nat) (L 174171 102%nat 87%nat) (L 174172 106%nat 192%nat) (L 174173 110%nat 489%nat) (L 364080 0%nat 1758%nat) (L 364081 0%nat 1759%nat));
  Entry (L 234167 847%nat 845%nat) (L 353681 116%nat 409%nat) (Port (L 256537 863%nat 455%nat) (L 174193 15%nat 149%nat) (L 174194 15%nat 150%nat) (L 174195 65%nat 17%nat) (L 174196 65%nat 18%nat) (L 174197 102%nat 88%nat) (L 174198 106%nat 193%nat) (L 174199 110%nat 490%nat) (L 364082 0%nat 1760%nat) (L 364083 0%nat 1761%nat));
  Entry (L 234168 847%nat 846%nat) (L 353266 116%nat 410%nat) (Port (L 256538 863%nat 456%nat) (L 174219 15%nat 151%nat) (L 174220 15%nat 152%nat) (L 174221 65%nat 19%nat) (L 174222 65%nat 20%nat) (L 174223 102%nat 89%nat) (L 174224 106%nat 194%nat) (L 174225 110%nat 491%nat) (L 364084 0%nat 1762%nat) (L 364085 0%nat 1763%nat));
  Entry (L 234169 847%nat 847%nat) (L 352832 116%nat 411%nat) (Port (L 256539 863%nat 457%nat) (L 174245 15%nat 153%nat) (L 174246 15%nat 154%nat) (L 174247 65%nat 21%nat) (L 174248 65%nat 22%nat) (L 174249 102%nat 90%nat) (L 174250 106%nat 195%nat) (L 174251 110%nat 492%nat) (L 364086 0%nat 1764%nat) (L 364087 0%nat 1765%nat));
  Entry (L 234170 847%nat 848%nat) (L 352424 116%nat 412%nat) (Port (L 256540 863%nat 458%nat) (L 174271 15%nat 155%nat) (L 174272 15%nat 156%nat) (L 174273 65%nat 23%nat) (L 174274 65%nat 24%nat) (L 174275 102%nat 91%nat) (L 174276 106%nat 196%nat) (L 174277 110%nat 493%nat) (L 364088 0%nat 1766%nat) (L 364089 0%nat 1767%nat));
  Entry (L 234171 847%nat 849%nat) (L 351973 116%nat 413%nat) (Port (L 256541 863%nat 459%nat) (L 174298 15%nat 157%nat) (L 174299 15%nat 158%nat) (L 174300 65%nat 25%nat) (L 174301 65%nat 26%nat) (L 174302 102%nat 92%nat) (L 174303 106%nat 197%nat) (L 174304 110%nat 494%nat) (L 364090 0%nat 1768%nat) (L 364091 0%nat 1769%nat));
  Entry (L 234172 847%nat 850%nat) (L 351520 116%nat 414%nat) (Port (L 256542 863%nat 460%nat) (L 174324 15%nat 159%nat) (L 174325 15%nat 160%nat) (L 174326 65%nat 27%nat) (L 174327 65%nat 28%nat) (L 174328 102%nat 93%nat) (L 174329 106%nat 198%nat) (L 174330 110%nat 495%nat) (L 364092 0%nat 1770%nat) (L 364093 0%nat 1771%nat));
  Entry (L 234173 847%nat 851%nat) (L 351078 116%nat 415%nat) (Port (L 256543 863%nat 461%nat) (L 174351 15%nat 161%nat) (L 174352 15%nat 162%nat) (L 174353 65%nat 29%nat) (L 174354 65%nat 30%nat) (L 174355 102%nat 94%nat) (L 174356 106%nat 199%nat) (L 174357 110%nat 496%nat) (L 364094 0%nat 1772%nat) (L 364095 0%nat 1773%nat));
  Entry (L 234174 847%nat 852%nat) (L 350614 116%nat 416%nat) (Port (L 256544 863%nat 462%nat) (L 174377 15%nat 163%nat) (L 174378 15%nat 164%nat) (L 174379 65%nat 31%nat) (L 174380 65%nat 32%nat) (L 174381 102%nat 95%nat) (L 174382 106%nat 200%nat) (L 174383 110%nat 497%nat) (L 364096 0%nat 1774%nat) (L 364097 0%nat 1775%nat));
  Entry (L 234176 847%nat 854%nat) (L 350169 116%nat 417%nat) (Port (L 256546 863%nat 464%nat) (L 174403 15%nat 165%nat) (L 174404 15%nat 166%nat) (L 174405 65%nat 33%nat) (L 174406 66%nat 0%nat) (L 174407 102%nat 96%nat) (L 174408 106%nat 201%nat) (L 174409 110%nat 498%nat) (L 364098 0%nat 1776%nat) (L 364099 0%nat 1777%nat));
  Entry (L 234177 847%nat 855%nat) (L 349716 116%nat 418%nat) (Port (L 256547 863%nat 465%nat) (L 174429 15%nat 167%nat) (L 174430 15%nat 168%nat) (L 174431 66%nat 1%nat) (L 174432 66%nat 2%nat) (L 174433 102%nat 97%nat) (L 174434 106%nat 202%nat) (L 174435 110%nat 499%nat) (L 364100 0%nat 1778%nat) (L 364101 0%nat 1779%nat));
  Entry (L 234178 847%nat 856%nat) (L 349285 116%nat 419%nat) (Port (L 256548 863%nat 466%nat) (L 174455 15%nat 169%nat) (L 174456 15%nat 170%nat) (L 174457 66%nat 3%nat) (L 174458 66%nat 4%nat) (L 174459 102%nat 98%nat) (L 174460 106%nat 203%nat) (L 174461 110%nat 500%nat) (L 364102 0%nat 1780%nat) (L 364103 0%nat 1781%nat));
  Entry (L 234179 847%nat 857%nat) (L 348870 116%nat 420%nat) (Port (L 256549 863%nat 467%nat) (L 174481 15%nat 171%nat) (L 174482 15%nat 172%nat) (L 174483 66%nat 5%nat) (L 174484 66%nat 6%nat) (L 174485 102%nat 99%nat) (L 174486 106%nat 204%nat) (L 174487 110%nat 501%nat) (L 364104 0%nat 1782%nat) (L 364105 0%nat 1783%nat));
  Entry (L 234180 847%nat 858%nat) (L 348450 116%nat 421%nat) (Port (L 256550 863%nat 468%nat) (L 174507 15%nat 173%nat) (L 174508 15%nat 174%nat) (L 174509 66%nat 7%nat) (L 174510 66%nat 8%nat) (L 174511 102%nat 100%nat) (L 174512 106%nat 205%nat) (L 174513 110%nat 502%nat) (L 364106 0%nat 1784%nat) (L 364107 0%nat 1785%nat));
  Entry (L 234181 847%nat 859%nat) (L 348058 116%nat 422%nat) (Port (L 256551 863%nat 469%nat) (L 174533 15%nat 175%nat) (L 174534 15%nat 176%nat) (L 174535 66%nat 9%nat) (L 174536 66%nat 10%nat) (L 174537 102%nat 101%nat) (L 174538 106%nat 206%nat) (L 174539 110%nat 503%nat) (L 364108 0%nat 1786%nat) (L 364109 0%nat 1787%nat));
  Entry (L 234182 847%nat 860%nat) (L 347610 116%nat 423%nat) (Port (L 256552 863%nat 470%nat) (L 174560 15%nat 177%nat) (L 174561 15%nat 178%nat) (L 174562 66%nat 11%nat) (L 174563 66%nat 12%nat) (L 174564 102%nat 102%nat) (L 174566 106%nat 207%nat) (L 174567 110%nat 504%nat) (L 364110 0%nat 1788%nat) (L 364111 0%nat 1789%nat));
  Entry (L 234183 847%nat 861%nat) (L 347160 116%nat 424%nat) (Port (L 256553 863%nat 471%nat) (L 174588 15%nat 179%nat) (L 174589 15%nat 180%nat) (L 174590 66%nat 13%nat) (L 174591 66%nat 14%nat) (L 174593 102%nat 103%nat) (L 174594 106%nat 208%nat) (L 174595 110%nat 505%nat) (L 364112 0%nat 1790%nat) (L 364113 0%nat 1791%nat));
  Entry (L 234184 847%nat 862%nat) (L 346715 116%nat 425%nat) (Port (L 256554 863%nat 472%nat) (L 174613 15%nat 181%nat) (L 174614 15%nat 182%nat) (L 174615 66%nat 15%nat) (L 174616 66%nat 16%nat) (L 174617 102%nat 104%nat) (L 174618 106%nat 209%nat) (L 174619 110%nat 506%nat) (L 364114 0%nat 1792%nat) (L 364115 0%nat 1793%nat));
  Entry (L 234185 847%nat 863%nat) (L 346253 117%nat 0%nat) (Port (L 256555 863%nat 473%nat) (L 174640 15%nat 183%nat) (L 174641 15%nat 184%nat) (L 174643 66%nat 17%nat) (L 174644 66%nat 18%nat) (L 174645 102%nat 105%nat) (L 174646 106%nat 210%nat) (L 174647 110%nat 507%nat) (L 364116 0%nat 1794%nat) (L 364117 0%nat 1795%nat));
  Entry (L 234187 847%nat 865%nat) (L 345806 117%nat 1%nat) (Port (L 256557 863%nat 475%nat) (L 174668 15%nat 185%nat) (L 174670 15%nat 186%nat) (L 174671 66%nat 19%nat) (L 174672 66%nat 20%nat) (L 174673 102%nat 106%nat) (L 174674 106%nat 211%nat) (L 174675 110%nat 508%nat) (L 364118 0%nat 1796%nat) (L 364119 0%nat 1797%nat));
  Entry (L 234188 847%nat 866%nat) (L 345347 117%nat 2%nat) (Port (L 256558 863%nat 476%nat) (L 174696 15%nat 187%nat) (L 174698 15%nat 188%nat) (L 174699 66%nat 21%nat) (L 174700 66%nat 22%nat) (L 174701 102%nat 107%nat) (L 174702 106%nat 212%nat) (L 174703 110%nat 509%nat) (L 364120 0%nat 1798%nat) (L 364121 0%nat 1799%nat))].
Definition entry_at r := nth (Z.to_nat (r-1)) entries (Entry origin origin Prf.port0).
Definition tag_at st r := word st (id (tag (port_at (entry_at r)))).
Definition cert e :=
  let c:=port_at e in
  atwidth (tag c) 7 /\ wired c /\
  drives (mask e) 32 (keep 32 (op (data c))) /\
  saves (cell e) 32 (mask e).
Lemma checked r : 0<r<32 -> cert (entry_at r).
Proof.
  intro A. replace r with (Z.of_nat (Z.to_nat (r-1)) + 1) by lia.
  assert (Z.to_nat (r-1)<31)%nat by lia. remember (Z.to_nat (r-1)) as i.
  do 31 (destruct i; [vm_compute;repeat constructor;discriminate|]). lia.
Qed.
Lemma row st r : 0<r<32 ->
  ReadLanes.bank_read st O r = word st (id (cell (entry_at r))).
Proof.
  intro A. replace r with (Z.of_nat (Z.to_nat (r-1)) + 1) by lia.
  assert (Z.to_nat (r-1)<31)%nat by lia. remember (Z.to_nat (r-1)) as i.
  do 31 (destruct i; [reflexivity|]). lia.
Qed.
Lemma word_at d st l w : observed d st -> atwidth l w ->
  0 <= word st (id l) < 2^w /\ rd d st (id l) = value w (word st (id l)).
Proof.
  intros H P. destruct (typed _ _ H _ _ _ _ P) as [R [x [A E]]].
  unfold word. rewrite R,E. split;[exact A|reflexivity].
Qed.
End StqDataArch.
