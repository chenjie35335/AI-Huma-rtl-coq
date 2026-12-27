From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.

From Huma Require Import HumaDutPipelineWriteDc HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval
 HumaDutNpcBankCheck.
Import NpcBankCheck NpcDeepLdEval.
From Huma Require Import HumaDutPipelineWriteEpoch HumaDutStqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineWriteRsPins.
Import PipelineWriteRsPins.
From Huma Require Import HumaDutPipelineWriteRsMux.
From Huma Require Import HumaDutPipelineLoadWordPins HumaDutResultCheck.
Module PipelineLoadRawPins.
Definition rows:= [
 [(L 358801 360 325);(L 358815 357 175);(L 358830 351 174);(L 358844 342 214)];
 [(L 358354 360 324);(L 358368 357 174);(L 358382 351 173);(L 358396 342 213)];
 [(L 357914 360 323);(L 357927 357 173);(L 357940 351 172);(L 357953 342 212)];
 [(L 357504 360 322);(L 357518 357 172);(L 357531 351 171);(L 357546 342 211)];
 [(L 357074 360 321);(L 357087 357 171);(L 357100 351 170);(L 357113 342 210)];
 [(L 356657 360 320);(L 356670 357 170);(L 356683 351 169);(L 356696 342 209)];
 [(L 356203 360 319);(L 356216 357 169);(L 356229 351 168);(L 356245 342 208)];
 [(L 355751 360 318);(L 355765 357 168);(L 355779 351 167);(L 355794 342 207)];
 [(L 355299 360 317);(L 355317 357 167);(L 355335 351 166);(L 355349 342 206)];
 [(L 354849 360 316);(L 354864 357 166);(L 354878 351 165);(L 354894 342 205)];
 [(L 354395 360 314);(L 354410 357 164);(L 354424 351 163);(L 354438 342 203)];
 [(L 353979 360 313);(L 353992 357 163);(L 354005 351 162);(L 354018 342 202)];
 [(L 353544 360 312);(L 353559 357 162);(L 353572 351 161);(L 353586 342 201)];
 [(L 353138 360 311);(L 353154 357 161);(L 353167 351 160);(L 353180 342 200)];
 [(L 352711 360 310);(L 352724 357 160);(L 352737 351 159);(L 352750 342 199)];
 [(L 352288 360 309);(L 352303 357 159);(L 352318 351 158);(L 352333 342 198)];
 [(L 351837 360 308);(L 351852 357 158);(L 351867 351 157);(L 351882 342 197)];
 [(L 351391 360 307);(L 351405 357 157);(L 351418 351 156);(L 351434 342 196)];
 [(L 350941 360 306);(L 350956 357 156);(L 350970 351 155);(L 350984 342 195)];
 [(L 350481 360 305);(L 350497 357 155);(L 350511 351 154);(L 350525 342 194)];
 [(L 350038 360 304);(L 350053 357 153);(L 350067 351 152);(L 350081 342 192)];
 [(L 349589 360 302);(L 349602 357 152);(L 349615 351 151);(L 349628 342 191)];
 [(L 349153 360 301);(L 349166 357 151);(L 349179 351 150);(L 349193 342 190)];
 [(L 348745 360 300);(L 348758 357 150);(L 348771 351 149);(L 348786 342 189)];
 [(L 348332 360 299);(L 348345 357 149);(L 348358 351 148);(L 348371 342 188)];
 [(L 347928 360 298);(L 347943 357 148);(L 347958 351 147);(L 347972 342 187)];
 [(L 347479 360 297);(L 347494 357 147);(L 347509 351 146);(L 347524 342 186)];
 [(L 347024 360 296);(L 347040 357 146);(L 347053 351 145);(L 347066 342 185)];
 [(L 346581 360 295);(L 346596 357 145);(L 346611 351 144);(L 346626 342 184)];
 [(L 346122 360 294);(L 346136 357 144);(L 346151 351 143);(L 346165 342 183)];
 [(L 345668 360 293);(L 345683 357 142);(L 345697 351 141);(L 345712 342 181)];
 [(L 345220 360 291);(L 345233 357 141);(L 345246 351 140);(L 345259 342 180)];
 [(L 344784 360 290);(L 344799 357 140);(L 344813 351 139);(L 344828 342 179)];
 [(L 344369 360 289);(L 344383 357 139);(L 344396 351 138);(L 344409 342 178)];
 [(L 343940 360 288);(L 343953 357 138);(L 343967 351 137);(L 343980 342 177)];
 [(L 343538 360 287);(L 343552 357 137);(L 343565 351 136);(L 343579 342 176)];
 [(L 343088 360 286);(L 343103 357 136);(L 343120 351 135);(L 343134 342 175)];
 [(L 342659 360 285);(L 342674 357 135);(L 342689 351 134);(L 342703 342 174)];
 [(L 342231 360 284);(L 342245 357 134);(L 342259 351 133);(L 342275 342 173)];
 [(L 341773 360 283);(L 341787 357 133);(L 341801 351 132);(L 341815 342 172)];
 [(L 341330 360 282);(L 341344 357 132);(L 341358 351 130);(L 341374 342 170)];
 [(L 339799 360 280);(L 339959 357 130);(L 340120 351 129);(L 340281 342 169)];
 [(L 334707 360 278);(L 334790 357 128);(L 334891 351 127);(L 335048 342 168)];
 [(L 329961 360 276);(L 330123 357 126);(L 330267 351 125);(L 330414 342 165)];
 [(L 324349 360 275);(L 324486 357 125);(L 324636 351 124);(L 324792 342 164)];
 [(L 318820 360 274);(L 318968 357 124);(L 319113 351 123);(L 319258 342 162)];
 [(L 313093 360 273);(L 313241 357 123);(L 313387 351 122);(L 313532 342 161)];
 [(L 307413 360 272);(L 307558 357 122);(L 307702 351 120);(L 307847 342 160)];
 [(L 301969 360 271);(L 302115 357 121);(L 302261 351 119);(L 302408 342 159)];
 [(L 296565 360 270);(L 296711 357 120);(L 296857 351 118);(L 297004 342 158)];
 [(L 291240 360 269);(L 291385 357 117);(L 291529 351 116);(L 291673 342 156)];
 [(L 285780 360 267);(L 285923 357 116);(L 286069 351 115);(L 286233 342 155)];
 [(L 281126 360 266);(L 281273 357 115);(L 281417 351 114);(L 281557 342 154)];
 [(L 278347 360 264);(L 278493 357 114);(L 278630 351 113);(L 278770 342 153)];
 [(L 272985 360 263);(L 273122 357 113);(L 273258 351 112);(L 273377 342 152)];
 [(L 358836 360 326);(L 358980 357 176);(L 359049 351 175);(L 359168 342 215)];
 [(L 354408 360 315);(L 354557 357 165);(L 354682 351 164);(L 354758 342 204)];
 [(L 349981 360 303);(L 350130 357 154);(L 350279 351 153);(L 350363 342 193)];
 [(L 345574 360 292);(L 345709 357 143);(L 345860 351 142);(L 345961 342 182)];
 [(L 341202 360 281);(L 341288 357 131);(L 341443 351 131);(L 341591 342 171)];
 [(L 290243 360 268);(L 291677 357 118);(L 293127 351 117);(L 294543 342 157)];
 [(L 281060 360 265);(L 294577 357 119);(L 308866 351 121);(L 323091 342 163)];
 [(L 334895 360 279);(L 334910 357 129);(L 334924 351 128);(L 334939 342 167)];
 [(L 334437 360 277);(L 334451 357 127);(L 334466 351 126);(L 334485 342 166)]].
Definition raw q i:=nth (17-i)%nat (nth (Z.to_nat q) rows []) (L 0 0 0).
Definition port i:=nth (17-i)%nat [(L 177377 359 573);(L 280996 355 634);(L 280998 348 52);(L 281000 338 60)] (L 0 0 0).
Definition pages:=[342;351;357;360]%nat.
Definition mask:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 857).
Definition check f n:=let q:=Z.of_nat n in
 (id (raw q 17)=?id (PipelineLoadWordPins.y (PipelineLoadWordPins.row q))) &&
 forallb (fun i=>drive f (raw q i) 32 (muxed q i raw 32 (op (port i)))) (seq 14 4).
Lemma checked:forallb (check (ResultCheck.cache mask)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wires q:0<=q<64 ->
 id (raw q 17)=id (PipelineLoadWordPins.y (PipelineLoadWordPins.row q)) /\
 forall i,(14<=i<18)%nat -> drives (raw q i) 32 (muxed q i raw 32 (op (port i))).
Proof.
 intro Q. pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold check in V. rewrite Z2Nat.id in V by lia. apply andb_prop in V as [X Y].
 split;[exact (proj1 (Z.eqb_eq _ _) X)|]. intros i I.
 exact (drive_ok _ _ _ _ (proj1 (forallb_forall _ _) Y i ltac:(apply in_seq;lia))).
Qed.
Lemma width i:(14<=i<18)%nat -> atwidth (port i) 32.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
End PipelineLoadRawPins.
