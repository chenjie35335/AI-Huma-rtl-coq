From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep
  HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutCsr.
Import Bank.

(* Ten RiscvTrans outputs have no physical register in this RV32 bank.
   The six nested CSR command paths each select a candidate only at the
   addressed register. Share this proof across the ten generated cones.
   The table below gives their common row offset and their actual net IDs.
   Every entry is checked against RV.decode, including those at which
   unrelated operands could otherwise leak through an unselected branch. *)
Module Absent.
Definition cone (off : nat) (addr : Z) (ids : list Z) :=
  let v i := nth i ids 0 in
  row_at cells 491 (107+off) = Some (post (v 0%nat) 1 (test (node 216475) (RV.lit 12 addr))) /\
  row_at cells 826 (326+off) = Some (mux (v 1%nat) (v 0%nat) (node 215200) zero) /\
  row_at cells 826 (472+off) = Some (mux (v 2%nat) 223308 (node (v 1%nat)) zero) /\
  row_at cells 826 (602+off) = Some (mux (v 3%nat) 96088 (node (v 2%nat)) zero) /\
  row_at cells 826 (722+off) = Some (mux (v 4%nat) 209438 (node (v 3%nat)) zero) /\
  row_at cells 826 (832+off) = Some (mux (v 5%nat) (v 0%nat) (node 72787) (node (v 4%nat))) /\
  row_at cells 827 (130+off) = Some (mux (v 6%nat) 223308 (node (v 5%nat)) (node (v 4%nat))) /\
  row_at cells 827 (272+off) = Some (mux (v 7%nat) 90726 (node (v 6%nat)) (node (v 4%nat))) /\
  row_at cells 827 (411+off) = Some (mux (v 8%nat) 98697 (node (v 7%nat)) (node (v 4%nat))) /\
  row_at cells 827 (548+off) = Some (mux (v 9%nat) 209427 (node (v 8%nat)) (node (v 4%nat))) /\
  row_at cells 827 (652+off) = Some (mux (v 10%nat) (v 0%nat) (node 72736) (node (v 9%nat))) /\
  row_at cells 827 (755+off) = Some (mux (v 11%nat) 223308 (node (v 10%nat)) (node (v 9%nat))) /\
  row_at cells 827 (858+off) = Some (mux (v 12%nat) 90726 (node (v 11%nat)) (node (v 9%nat))) /\
  row_at cells 827 (961+off) = Some (mux (v 13%nat) 98697 (node (v 12%nat)) (node (v 9%nat))) /\
  row_at cells 828 (24+off) = Some (mux (v 14%nat) 209426 (node (v 13%nat)) (node (v 9%nat))) /\
  row_at cells 828 (128+off) = Some (mux (v 15%nat) (v 0%nat) immediate (node (v 14%nat))) /\
  row_at cells 828 (232+off) = Some (mux (v 16%nat) 223308 (node (v 15%nat)) (node (v 14%nat))) /\
  row_at cells 828 (335+off) = Some (mux (v 17%nat) 223394 (node (v 14%nat)) (node (v 16%nat))) /\
  row_at cells 828 (439+off) = Some (mux (v 18%nat) 209413 (node (v 17%nat)) (node (v 14%nat))) /\
  row_at cells 828 (544+off) = Some (mux (v 19%nat) (v 0%nat) (node 72652) (node (v 18%nat))) /\
  row_at cells 828 (654+off) = Some (mux (v 20%nat) 223308 (node (v 19%nat)) (node (v 18%nat))) /\
  row_at cells 828 (763+off) = Some (mux (v 21%nat) 90726 (node (v 20%nat)) (node (v 18%nat))) /\
  row_at cells 828 (874+off) = Some (mux (v 22%nat) 98697 (node (v 21%nat)) (node (v 18%nat))) /\
  row_at cells 829 (283+off) = Some (mux (v 23%nat) 209404 (node (v 22%nat)) (node (v 18%nat))) /\
  row_at cells 829 (859+off) = Some (mux (v 24%nat) (v 0%nat) (node 72602) (node (v 23%nat))) /\
  row_at cells 830 (334+off) = Some (mux (v 25%nat) 223308 (node (v 24%nat)) (node (v 23%nat))) /\
  row_at cells 830 (814+off) = Some (mux (v 26%nat) 90726 (node (v 25%nat)) (node (v 23%nat))) /\
  row_at cells 831 (95+off) = Some (mux (v 27%nat) 223326 (node (v 23%nat)) (node (v 26%nat))) /\
  row_at cells 831 (371+off) = Some (mux (v 28%nat) 209402 (node (v 27%nat)) (node (v 23%nat))) /\
  row_at cells 832 (151+off) = Some (mux (v 29%nat) 209125 (node (v 28%nat)) zero) /\
  row_at cells 832 (287+off) = Some (mux (v 30%nat) 104581 (node (v 29%nat)) zero) /\
  row_at cells 832 (421+off) = Some (mux (v 31%nat) 208728 zero (node (v 30%nat))).

Lemma cone_zero {d st} (F : Frame d st) off addr ids :
  cone off addr ids ->
  0 <= addr < 2^12 ->
  ~ DutTrace.signal st 216475 12 addr ->
  low_word (d:=d) (st:=st) (node (nth 31 ids 0)).
Proof.
  unfold cone. cbn zeta.
  intros (R0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & R28 & R29 & R30 & R31) B Miss.
  pose proof (excluded F _ _ _ _ R0 B Miss) as Sel.
  assert (Z0 : low_word (d:=d) (st:=st) zero) by reflexivity.
  pose proof (avail F 820%nat 346%nat 72602 32 ltac:(vm_compute;split;reflexivity)) as W72602.
  pose proof (avail F 820%nat 347%nat 72652 32 ltac:(vm_compute;split;reflexivity)) as W72652.
  pose proof (avail F 826%nat 441%nat 72736 32 ltac:(vm_compute;split;reflexivity)) as W72736.
  pose proof (avail F 826%nat 312%nat 72787 32 ltac:(vm_compute;split;reflexivity)) as W72787.
  pose proof (avail F 431%nat 456%nat 90726 1 ltac:(vm_compute;split;reflexivity)) as W90726.
  pose proof (avail F 819%nat 719%nat 96088 1 ltac:(vm_compute;split;reflexivity)) as W96088.
  pose proof (avail F 819%nat 718%nat 98697 1 ltac:(vm_compute;split;reflexivity)) as W98697.
  pose proof (avail F 105%nat 113%nat 104581 1 ltac:(vm_compute;split;reflexivity)) as W104581.
  pose proof (avail F 160%nat 14%nat 208728 1 ltac:(vm_compute;split;reflexivity)) as W208728.
  pose proof (avail F 191%nat 81%nat 209125 1 ltac:(vm_compute;split;reflexivity)) as W209125.
  pose proof (avail F 198%nat 111%nat 209402 1 ltac:(vm_compute;split;reflexivity)) as W209402.
  pose proof (avail F 198%nat 112%nat 209404 1 ltac:(vm_compute;split;reflexivity)) as W209404.
  pose proof (avail F 198%nat 113%nat 209413 1 ltac:(vm_compute;split;reflexivity)) as W209413.
  pose proof (avail F 198%nat 114%nat 209426 1 ltac:(vm_compute;split;reflexivity)) as W209426.
  pose proof (avail F 198%nat 115%nat 209427 1 ltac:(vm_compute;split;reflexivity)) as W209427.
  pose proof (avail F 198%nat 116%nat 209438 1 ltac:(vm_compute;split;reflexivity)) as W209438.
  pose proof (avail F 427%nat 708%nat 210259 5 ltac:(vm_compute;split;reflexivity)) as W210259.
  pose proof (avail F 826%nat 228%nat 215200 32 ltac:(vm_compute;split;reflexivity)) as W215200.
  pose proof (avail F 819%nat 265%nat 223308 1 ltac:(vm_compute;split;reflexivity)) as W223308.
  pose proof (avail F 819%nat 567%nat 223326 1 ltac:(vm_compute;split;reflexivity)) as W223326.
  pose proof (avail F 819%nat 568%nat 223394 1 ltac:(vm_compute;split;reflexivity)) as W223394.
  pose proof (avail_imm W210259) as Imm.
  pose proof (skip F _ _ _ _ _ _ R1 Sel W215200 Z0) as L1.
  pose proof (both F _ _ _ _ _ _ R2 W223308 L1 Z0) as L2.
  pose proof (both F _ _ _ _ _ _ R3 W96088 L2 Z0) as L3.
  pose proof (both F _ _ _ _ _ _ R4 W209438 L3 Z0) as L4.
  pose proof (skip F _ _ _ _ _ _ R5 Sel W72787 L4) as L5.
  pose proof (both F _ _ _ _ _ _ R6 W223308 L5 L4) as L6.
  pose proof (both F _ _ _ _ _ _ R7 W90726 L6 L4) as L7.
  pose proof (both F _ _ _ _ _ _ R8 W98697 L7 L4) as L8.
  pose proof (both F _ _ _ _ _ _ R9 W209427 L8 L4) as L9.
  pose proof (skip F _ _ _ _ _ _ R10 Sel W72736 L9) as L10.
  pose proof (both F _ _ _ _ _ _ R11 W223308 L10 L9) as L11.
  pose proof (both F _ _ _ _ _ _ R12 W90726 L11 L9) as L12.
  pose proof (both F _ _ _ _ _ _ R13 W98697 L12 L9) as L13.
  pose proof (both F _ _ _ _ _ _ R14 W209426 L13 L9) as L14.
  pose proof (skip F _ _ _ _ _ _ R15 Sel Imm L14) as L15.
  pose proof (both F _ _ _ _ _ _ R16 W223308 L15 L14) as L16.
  pose proof (both F _ _ _ _ _ _ R17 W223394 L14 L16) as L17.
  pose proof (both F _ _ _ _ _ _ R18 W209413 L17 L14) as L18.
  pose proof (skip F _ _ _ _ _ _ R19 Sel W72652 L18) as L19.
  pose proof (both F _ _ _ _ _ _ R20 W223308 L19 L18) as L20.
  pose proof (both F _ _ _ _ _ _ R21 W90726 L20 L18) as L21.
  pose proof (both F _ _ _ _ _ _ R22 W98697 L21 L18) as L22.
  pose proof (both F _ _ _ _ _ _ R23 W209404 L22 L18) as L23.
  pose proof (skip F _ _ _ _ _ _ R24 Sel W72602 L23) as L24.
  pose proof (both F _ _ _ _ _ _ R25 W223308 L24 L23) as L25.
  pose proof (both F _ _ _ _ _ _ R26 W90726 L25 L23) as L26.
  pose proof (both F _ _ _ _ _ _ R27 W223326 L23 L26) as L27.
  pose proof (both F _ _ _ _ _ _ R28 W209402 L27 L23) as L28.
  pose proof (both F _ _ _ _ _ _ R29 W209125 L28 Z0) as L29.
  pose proof (both F _ _ _ _ _ _ R30 W104581 L29 Z0) as L30.
  pose proof (both F _ _ _ _ _ _ R31 W208728 Z0 L30) as L31.
  exact L31.
Qed.

Definition path36 : list Z :=
  [87641;87328;87341;87354;87367;87384;87397;87408;
   87412;87421;87442;87455;87469;87482;87495;87512;
   87525;87546;87559;87576;87589;87602;87615;87628;
   87650;87654;87665;87686;87699;87713;87726;100524].
Lemma cone36 : cone 8%nat 774 path36.
Proof. vm_compute. repeat split. Qed.
Definition path44 : list Z :=
  [88475;88161;88174;88187;88201;88218;88231;88244;
   88257;88270;88291;88304;88317;88330;88343;88360;
   88373;88385;88390;88409;88422;88435;88449;88462;
   88484;88497;88514;88535;88548;88561;88574;100628].
Lemma cone44 : cone 10%nat 262 path44.
Proof. vm_compute. repeat split. Qed.
Definition path54 : list Z :=
  [84265;83968;83981;83994;83997;84008;84021;84034;
   84047;84060;84081;84094;84107;84121;84134;84151;
   84164;84186;84199;84216;84229;84240;84243;84252;
   84274;84287;84304;84325;84338;84351;84365;100566].
Lemma cone54 : cone 0%nat 928 path54.
Proof. vm_compute. repeat split. Qed.
Definition path55 : list Z :=
  [84698;84382;84395;84408;84421;84443;84456;84469;
   84482;84485;84496;84509;84522;84535;84548;84569;
   84582;84599;84612;84633;84646;84659;84672;84685;
   84703;84716;84727;84738;84751;84764;84777;100570].
Lemma cone55 : cone 1%nat 929 path55.
Proof. vm_compute. repeat split. Qed.
Definition path56 : list Z :=
  [85112;84798;84811;84824;84837;84855;84868;84881;
   84894;84907;84929;84942;84955;84968;84972;84983;
   84996;85017;85030;85047;85060;85073;85086;85099;
   85121;85134;85151;85173;85186;85199;85212;100577].
Lemma cone56 : cone 2%nat 930 path56.
Proof. vm_compute. repeat split. Qed.
Definition path57 : list Z :=
  [85531;85218;85227;85240;85253;85274;85287;85300;
   85313;85326;85343;85356;85369;85382;85395;85417;
   85430;85447;85458;85464;85479;85492;85505;85518;
   85536;85549;85570;85587;85600;85613;85626;100593].
Lemma cone57 : cone 3%nat 931 path57.
Proof. vm_compute. repeat split. Qed.
Definition path58 : list Z :=
  [85950;85648;85661;85674;85687;85702;85706;85715;
   85728;85741;85762;85775;85788;85801;85814;85831;
   85844;85865;85878;85896;85909;85922;85935;85946;
   85953;85968;85985;86006;86019;86032;86045;100600].
Lemma cone58 : cone 4%nat 944 path58.
Proof. vm_compute. repeat split. Qed.
Definition path59 : list Z :=
  [86380;86062;86075;86088;86101;86122;86136;86149;
   86162;86175;86190;86194;86203;86216;86229;86250;
   86263;86280;86293;86314;86327;86340;86353;86366;
   86385;86398;86419;86434;86438;86447;86460;100602].
Lemma cone59 : cone 5%nat 945 path59.
Proof. vm_compute. repeat split. Qed.
Definition path60 : list Z :=
  [86792;86481;86494;86507;86520;86537;86550;86563;
   86576;86589;86610;86623;86636;86649;86662;86677;
   86680;86697;86710;86727;86740;86753;86766;86779;
   86801;86814;86831;86852;86866;86879;86892;100603].
Lemma cone60 : cone 6%nat 946 path60.
Proof. vm_compute. repeat split. Qed.
Definition path61 : list Z :=
  [87211;86909;86920;86924;86933;86954;86967;86981;
   86994;87007;87024;87037;87050;87063;87076;87097;
   87110;87127;87140;87161;87165;87170;87185;87198;
   87216;87230;87251;87268;87281;87294;87307;100606].
Lemma cone61 : cone 7%nat 947 path61.
Proof. vm_compute. repeat split. Qed.
End Absent.
