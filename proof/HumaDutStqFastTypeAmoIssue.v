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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitPins HumaDutExLoadBits.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots.
Import StqFastTypeAmoSlots.
From Huma Require Import HumaDutResultCheck.
Module StqFastTypeAmoIssue.
Definition ports i:=nth i [
 (Merge (ReadZero.L 27109 395 35) (Merge (ReadZero.L 27107 392 21) (Merge (ReadZero.L 27104 390 39) (Merge (ReadZero.L 27102 387 500) (Merge (ReadZero.L 27100 385 175) (Merge (ReadZero.L 27098 383 1023) (Merge (ReadZero.L 27096 382 246) (Merge (ReadZero.L 27093 380 763) (Merge (ReadZero.L 27091 379 163) (Merge (ReadZero.L 27089 377 79) (Merge (ReadZero.L 27087 365 97) (Merge (ReadZero.L 27085 360 437) (Merge (ReadZero.L 27082 360 68) (Merge (ReadZero.L 27080 359 70) (Merge (ReadZero.L 27078 358 46) (Merge (ReadZero.L 27076 357 220) (Merge (ReadZero.L 27074 356 68) (Merge (ReadZero.L 27072 355 176) (Merge (ReadZero.L 27070 352 33) (Merge (ReadZero.L 27068 348 126) (Merge (ReadZero.L 27066 345 186) (Merge (ReadZero.L 27064 342 275) (Merge (ReadZero.L 27061 338 145) (Merge (ReadZero.L 27059 332 117) (Merge (ReadZero.L 27057 327 172) (Merge (ReadZero.L 27055 323 837) (Merge (ReadZero.L 27053 320 13) (Merge (ReadZero.L 27051 312 119) (Merge (ReadZero.L 27049 307 189) (Merge (ReadZero.L 27047 304 262) (Merge (ReadZero.L 27045 301 45) (Merge (ReadZero.L 27043 296 789) (Merge (ReadZero.L 27040 296 51) (Merge (ReadZero.L 27038 294 20) (Merge (ReadZero.L 27036 287 382) (Merge (ReadZero.L 27034 286 404) (Merge (ReadZero.L 27032 285 96) (Merge (ReadZero.L 27030 279 493) (Merge (ReadZero.L 27028 278 623) (Merge (ReadZero.L 27026 277 16) (Merge (ReadZero.L 27024 270 336) (Merge (ReadZero.L 27022 269 441) (Merge (ReadZero.L 27019 268 379) (Merge (ReadZero.L 27017 268 18) (Merge (ReadZero.L 27015 267 585) (Merge (ReadZero.L 27013 265 14) (Merge (ReadZero.L 27011 250 1034) (Merge (ReadZero.L 27009 250 83) (Merge (ReadZero.L 27007 247 110) (Merge (ReadZero.L 27005 222 219) (Merge (ReadZero.L 27003 218 236) (Merge (ReadZero.L 27001 216 3) (Merge (ReadZero.L 26998 197 293) (Merge (ReadZero.L 26996 196 397) (Merge (ReadZero.L 26994 195 31) (Merge (ReadZero.L 26992 193 33) (Merge (ReadZero.L 26990 190 543) (Merge (ReadZero.L 26987 185 6) (Merge (ReadZero.L 26985 163 206) (Merge (ReadZero.L 26983 162 78) (Merge (ReadZero.L 26981 161 130) (Merge (ReadZero.L 26979 160 81) (Merge (ReadZero.L 26976 156 1008) (Mask (ReadZero.L 26974 145 10) 0 (Tap 26933 64 (Some 0) 133 38))
 (Mask (ReadZero.L 26975 145 11) 1 (Tap 26933 64 (Some 1) 133 38)))
 (Mask (ReadZero.L 26978 145 12) 2 (Tap 26933 64 (Some 2) 133 38)))
 (Mask (ReadZero.L 26980 146 0) 3 (Tap 26933 64 (Some 3) 133 38)))
 (Mask (ReadZero.L 26982 146 1) 4 (Tap 26933 64 (Some 4) 133 38)))
 (Mask (ReadZero.L 26984 146 2) 5 (Tap 26933 64 (Some 5) 133 38)))
 (Mask (ReadZero.L 26986 146 3) 6 (Tap 26933 64 (Some 6) 133 38)))
 (Mask (ReadZero.L 26989 146 4) 7 (Tap 26933 64 (Some 7) 133 38)))
 (Mask (ReadZero.L 26991 146 5) 8 (Tap 26933 64 (Some 8) 133 38)))
 (Mask (ReadZero.L 26993 146 6) 9 (Tap 26933 64 (Some 9) 133 38)))
 (Mask (ReadZero.L 26995 146 7) 10 (Tap 26933 64 (Some 10) 133 38)))
 (Mask (ReadZero.L 26997 146 8) 11 (Tap 26933 64 (Some 11) 133 38)))
 (Mask (ReadZero.L 27000 146 9) 12 (Tap 26933 64 (Some 12) 133 38)))
 (Mask (ReadZero.L 27002 146 10) 13 (Tap 26933 64 (Some 13) 133 38)))
 (Mask (ReadZero.L 27004 147 0) 14 (Tap 26933 64 (Some 14) 133 38)))
 (Mask (ReadZero.L 27006 147 1) 15 (Tap 26933 64 (Some 15) 133 38)))
 (Mask (ReadZero.L 27008 147 2) 16 (Tap 26933 64 (Some 16) 133 38)))
 (Mask (ReadZero.L 27010 147 3) 17 (Tap 26933 64 (Some 17) 133 38)))
 (Mask (ReadZero.L 27012 147 4) 18 (Tap 26933 64 (Some 18) 133 38)))
 (Mask (ReadZero.L 27014 147 5) 19 (Tap 26933 64 (Some 19) 133 38)))
 (Mask (ReadZero.L 27016 147 6) 20 (Tap 26933 64 (Some 20) 133 38)))
 (Mask (ReadZero.L 27018 147 7) 21 (Tap 26933 64 (Some 21) 133 38)))
 (Mask (ReadZero.L 27021 147 8) 22 (Tap 26933 64 (Some 22) 133 38)))
 (Mask (ReadZero.L 27023 147 9) 23 (Tap 26933 64 (Some 23) 133 38)))
 (Mask (ReadZero.L 27025 147 10) 24 (Tap 26933 64 (Some 24) 133 38)))
 (Mask (ReadZero.L 27027 148 0) 25 (Tap 26933 64 (Some 25) 133 38)))
 (Mask (ReadZero.L 27029 148 1) 26 (Tap 26933 64 (Some 26) 133 38)))
 (Mask (ReadZero.L 27031 148 2) 27 (Tap 26933 64 (Some 27) 133 38)))
 (Mask (ReadZero.L 27033 148 3) 28 (Tap 26933 64 (Some 28) 133 38)))
 (Mask (ReadZero.L 27035 148 4) 29 (Tap 26933 64 (Some 29) 133 38)))
 (Mask (ReadZero.L 27037 148 5) 30 (Tap 26933 64 (Some 30) 133 38)))
 (Mask (ReadZero.L 27039 148 6) 31 (Tap 26933 64 (Some 31) 133 38)))
 (Mask (ReadZero.L 27042 148 7) 32 (Tap 26933 64 (Some 32) 133 38)))
 (Mask (ReadZero.L 27044 148 8) 33 (Tap 26933 64 (Some 33) 133 38)))
 (Mask (ReadZero.L 27046 148 9) 34 (Tap 26933 64 (Some 34) 133 38)))
 (Mask (ReadZero.L 27048 148 10) 35 (Tap 26933 64 (Some 35) 133 38)))
 (Mask (ReadZero.L 27050 149 0) 36 (Tap 26933 64 (Some 36) 133 38)))
 (Mask (ReadZero.L 27052 149 1) 37 (Tap 26933 64 (Some 37) 133 38)))
 (Mask (ReadZero.L 27054 149 2) 38 (Tap 26933 64 (Some 38) 133 38)))
 (Mask (ReadZero.L 27056 149 3) 39 (Tap 26933 64 (Some 39) 133 38)))
 (Mask (ReadZero.L 27058 149 4) 40 (Tap 26933 64 (Some 40) 133 38)))
 (Mask (ReadZero.L 27060 149 5) 41 (Tap 26933 64 (Some 41) 133 38)))
 (Mask (ReadZero.L 27063 149 6) 42 (Tap 26933 64 (Some 42) 133 38)))
 (Mask (ReadZero.L 27065 149 7) 43 (Tap 26933 64 (Some 43) 133 38)))
 (Mask (ReadZero.L 27067 149 8) 44 (Tap 26933 64 (Some 44) 133 38)))
 (Mask (ReadZero.L 27069 149 9) 45 (Tap 26933 64 (Some 45) 133 38)))
 (Mask (ReadZero.L 27071 149 10) 46 (Tap 26933 64 (Some 46) 133 38)))
 (Mask (ReadZero.L 27073 150 0) 47 (Tap 26933 64 (Some 47) 133 38)))
 (Mask (ReadZero.L 27075 150 1) 48 (Tap 26933 64 (Some 48) 133 38)))
 (Mask (ReadZero.L 27077 150 2) 49 (Tap 26933 64 (Some 49) 133 38)))
 (Mask (ReadZero.L 27079 150 3) 50 (Tap 26933 64 (Some 50) 133 38)))
 (Mask (ReadZero.L 27081 150 4) 51 (Tap 26933 64 (Some 51) 133 38)))
 (Mask (ReadZero.L 27084 150 5) 52 (Tap 26933 64 (Some 52) 133 38)))
 (Mask (ReadZero.L 27086 150 6) 53 (Tap 26933 64 (Some 53) 133 38)))
 (Mask (ReadZero.L 27088 150 7) 54 (Tap 26933 64 (Some 54) 133 38)))
 (Mask (ReadZero.L 27090 150 8) 55 (Tap 26933 64 (Some 55) 133 38)))
 (Mask (ReadZero.L 27092 150 9) 56 (Tap 26933 64 (Some 56) 133 38)))
 (Mask (ReadZero.L 27095 150 10) 57 (Tap 26933 64 (Some 57) 133 38)))
 (Mask (ReadZero.L 27097 151 0) 58 (Tap 26933 64 (Some 58) 133 38)))
 (Mask (ReadZero.L 27099 151 1) 59 (Tap 26933 64 (Some 59) 133 38)))
 (Mask (ReadZero.L 27101 151 2) 60 (Tap 26933 64 (Some 60) 133 38)))
 (Mask (ReadZero.L 27103 151 3) 61 (Tap 26933 64 (Some 61) 133 38)))
 (Mask (ReadZero.L 27106 151 4) 62 (Tap 26933 64 (Some 62) 133 38)))
 (Mask (ReadZero.L 27108 151 5) 63 (Tap 26933 64 (Some 63) 133 38)));
 (Merge (ReadZero.L 27267 418 94) (Merge (ReadZero.L 27265 416 435) (Merge (ReadZero.L 27263 415 44) (Merge (ReadZero.L 27261 409 55) (Merge (ReadZero.L 27258 405 217) (Merge (ReadZero.L 27256 402 554) (Merge (ReadZero.L 27254 395 34) (Merge (ReadZero.L 27252 392 20) (Merge (ReadZero.L 27250 390 38) (Merge (ReadZero.L 27248 387 499) (Merge (ReadZero.L 27246 385 174) (Merge (ReadZero.L 27244 383 1022) (Merge (ReadZero.L 27242 382 245) (Merge (ReadZero.L 27240 380 762) (Merge (ReadZero.L 27237 379 162) (Merge (ReadZero.L 27235 377 78) (Merge (ReadZero.L 27233 365 96) (Merge (ReadZero.L 27231 360 436) (Merge (ReadZero.L 27229 360 67) (Merge (ReadZero.L 27227 359 69) (Merge (ReadZero.L 27225 358 45) (Merge (ReadZero.L 27223 357 219) (Merge (ReadZero.L 27221 356 67) (Merge (ReadZero.L 27219 355 175) (Merge (ReadZero.L 27216 352 32) (Merge (ReadZero.L 27214 348 125) (Merge (ReadZero.L 27212 345 185) (Merge (ReadZero.L 27210 342 274) (Merge (ReadZero.L 27208 338 144) (Merge (ReadZero.L 27206 332 116) (Merge (ReadZero.L 27204 327 171) (Merge (ReadZero.L 27202 323 836) (Merge (ReadZero.L 27200 320 12) (Merge (ReadZero.L 27198 312 118) (Merge (ReadZero.L 27195 307 188) (Merge (ReadZero.L 27193 304 261) (Merge (ReadZero.L 27191 301 44) (Merge (ReadZero.L 27189 296 788) (Merge (ReadZero.L 27187 296 50) (Merge (ReadZero.L 27185 294 19) (Merge (ReadZero.L 27183 287 381) (Merge (ReadZero.L 27181 286 403) (Merge (ReadZero.L 27179 285 95) (Merge (ReadZero.L 27177 279 492) (Merge (ReadZero.L 27174 278 622) (Merge (ReadZero.L 27172 277 15) (Merge (ReadZero.L 27170 270 335) (Merge (ReadZero.L 27168 269 440) (Merge (ReadZero.L 27166 268 378) (Merge (ReadZero.L 27164 268 17) (Merge (ReadZero.L 27162 267 584) (Merge (ReadZero.L 27160 265 13) (Merge (ReadZero.L 27158 250 1033) (Merge (ReadZero.L 27156 250 82) (Merge (ReadZero.L 27153 247 109) (Merge (ReadZero.L 27151 222 218) (Merge (ReadZero.L 27149 218 235) (Merge (ReadZero.L 27147 216 2) (Merge (ReadZero.L 27145 197 292) (Merge (ReadZero.L 27143 196 396) (Merge (ReadZero.L 27141 195 30) (Merge (ReadZero.L 27139 193 32) (Merge (ReadZero.L 27137 190 542) (Mask (ReadZero.L 27134 179 11) 0 (Tap 26950 64 (Some 0) 163 205))
 (Mask (ReadZero.L 27136 179 12) 1 (Tap 26950 64 (Some 1) 163 205)))
 (Mask (ReadZero.L 27138 179 13) 2 (Tap 26950 64 (Some 2) 163 205)))
 (Mask (ReadZero.L 27140 180 0) 3 (Tap 26950 64 (Some 3) 163 205)))
 (Mask (ReadZero.L 27142 180 1) 4 (Tap 26950 64 (Some 4) 163 205)))
 (Mask (ReadZero.L 27144 180 2) 5 (Tap 26950 64 (Some 5) 163 205)))
 (Mask (ReadZero.L 27146 180 3) 6 (Tap 26950 64 (Some 6) 163 205)))
 (Mask (ReadZero.L 27148 180 4) 7 (Tap 26950 64 (Some 7) 163 205)))
 (Mask (ReadZero.L 27150 180 5) 8 (Tap 26950 64 (Some 8) 163 205)))
 (Mask (ReadZero.L 27152 180 6) 9 (Tap 26950 64 (Some 9) 163 205)))
 (Mask (ReadZero.L 27154 180 7) 10 (Tap 26950 64 (Some 10) 163 205)))
 (Mask (ReadZero.L 27157 180 8) 11 (Tap 26950 64 (Some 11) 163 205)))
 (Mask (ReadZero.L 27159 180 9) 12 (Tap 26950 64 (Some 12) 163 205)))
 (Mask (ReadZero.L 27161 180 10) 13 (Tap 26950 64 (Some 13) 163 205)))
 (Mask (ReadZero.L 27163 181 0) 14 (Tap 26950 64 (Some 14) 163 205)))
 (Mask (ReadZero.L 27165 181 1) 15 (Tap 26950 64 (Some 15) 163 205)))
 (Mask (ReadZero.L 27167 181 2) 16 (Tap 26950 64 (Some 16) 163 205)))
 (Mask (ReadZero.L 27169 181 3) 17 (Tap 26950 64 (Some 17) 163 205)))
 (Mask (ReadZero.L 27171 181 4) 18 (Tap 26950 64 (Some 18) 163 205)))
 (Mask (ReadZero.L 27173 181 5) 19 (Tap 26950 64 (Some 19) 163 205)))
 (Mask (ReadZero.L 27175 181 6) 20 (Tap 26950 64 (Some 20) 163 205)))
 (Mask (ReadZero.L 27178 181 7) 21 (Tap 26950 64 (Some 21) 163 205)))
 (Mask (ReadZero.L 27180 181 8) 22 (Tap 26950 64 (Some 22) 163 205)))
 (Mask (ReadZero.L 27182 181 9) 23 (Tap 26950 64 (Some 23) 163 205)))
 (Mask (ReadZero.L 27184 181 10) 24 (Tap 26950 64 (Some 24) 163 205)))
 (Mask (ReadZero.L 27186 182 0) 25 (Tap 26950 64 (Some 25) 163 205)))
 (Mask (ReadZero.L 27188 182 1) 26 (Tap 26950 64 (Some 26) 163 205)))
 (Mask (ReadZero.L 27190 182 2) 27 (Tap 26950 64 (Some 27) 163 205)))
 (Mask (ReadZero.L 27192 182 3) 28 (Tap 26950 64 (Some 28) 163 205)))
 (Mask (ReadZero.L 27194 182 4) 29 (Tap 26950 64 (Some 29) 163 205)))
 (Mask (ReadZero.L 27196 182 5) 30 (Tap 26950 64 (Some 30) 163 205)))
 (Mask (ReadZero.L 27199 182 6) 31 (Tap 26950 64 (Some 31) 163 205)))
 (Mask (ReadZero.L 27201 182 7) 32 (Tap 26950 64 (Some 32) 163 205)))
 (Mask (ReadZero.L 27203 182 8) 33 (Tap 26950 64 (Some 33) 163 205)))
 (Mask (ReadZero.L 27205 182 9) 34 (Tap 26950 64 (Some 34) 163 205)))
 (Mask (ReadZero.L 27207 182 10) 35 (Tap 26950 64 (Some 35) 163 205)))
 (Mask (ReadZero.L 27209 183 0) 36 (Tap 26950 64 (Some 36) 163 205)))
 (Mask (ReadZero.L 27211 183 1) 37 (Tap 26950 64 (Some 37) 163 205)))
 (Mask (ReadZero.L 27213 183 2) 38 (Tap 26950 64 (Some 38) 163 205)))
 (Mask (ReadZero.L 27215 183 3) 39 (Tap 26950 64 (Some 39) 163 205)))
 (Mask (ReadZero.L 27217 183 4) 40 (Tap 26950 64 (Some 40) 163 205)))
 (Mask (ReadZero.L 27220 183 5) 41 (Tap 26950 64 (Some 41) 163 205)))
 (Mask (ReadZero.L 27222 183 6) 42 (Tap 26950 64 (Some 42) 163 205)))
 (Mask (ReadZero.L 27224 183 7) 43 (Tap 26950 64 (Some 43) 163 205)))
 (Mask (ReadZero.L 27226 183 8) 44 (Tap 26950 64 (Some 44) 163 205)))
 (Mask (ReadZero.L 27228 183 9) 45 (Tap 26950 64 (Some 45) 163 205)))
 (Mask (ReadZero.L 27230 183 10) 46 (Tap 26950 64 (Some 46) 163 205)))
 (Mask (ReadZero.L 27232 184 0) 47 (Tap 26950 64 (Some 47) 163 205)))
 (Mask (ReadZero.L 27234 184 1) 48 (Tap 26950 64 (Some 48) 163 205)))
 (Mask (ReadZero.L 27236 184 2) 49 (Tap 26950 64 (Some 49) 163 205)))
 (Mask (ReadZero.L 27238 184 3) 50 (Tap 26950 64 (Some 50) 163 205)))
 (Mask (ReadZero.L 27241 184 4) 51 (Tap 26950 64 (Some 51) 163 205)))
 (Mask (ReadZero.L 27243 184 5) 52 (Tap 26950 64 (Some 52) 163 205)))
 (Mask (ReadZero.L 27245 184 6) 53 (Tap 26950 64 (Some 53) 163 205)))
 (Mask (ReadZero.L 27247 184 7) 54 (Tap 26950 64 (Some 54) 163 205)))
 (Mask (ReadZero.L 27249 184 8) 55 (Tap 26950 64 (Some 55) 163 205)))
 (Mask (ReadZero.L 27251 184 9) 56 (Tap 26950 64 (Some 56) 163 205)))
 (Mask (ReadZero.L 27253 184 10) 57 (Tap 26950 64 (Some 57) 163 205)))
 (Mask (ReadZero.L 27255 185 0) 58 (Tap 26950 64 (Some 58) 163 205)))
 (Mask (ReadZero.L 27257 185 1) 59 (Tap 26950 64 (Some 59) 163 205)))
 (Mask (ReadZero.L 27259 185 2) 60 (Tap 26950 64 (Some 60) 163 205)))
 (Mask (ReadZero.L 27262 185 3) 61 (Tap 26950 64 (Some 61) 163 205)))
 (Mask (ReadZero.L 27264 185 4) 62 (Tap 26950 64 (Some 62) 163 205)))
 (Mask (ReadZero.L 27266 185 5) 63 (Tap 26950 64 (Some 63) 163 205)));
 (Merge (ReadZero.L 27424 440 41) (Merge (ReadZero.L 27422 436 355) (Merge (ReadZero.L 27420 433 43) (Merge (ReadZero.L 27418 429 87) (Merge (ReadZero.L 27416 426 106) (Merge (ReadZero.L 27414 419 928) (Merge (ReadZero.L 27412 418 93) (Merge (ReadZero.L 27410 416 434) (Merge (ReadZero.L 27408 415 43) (Merge (ReadZero.L 27406 409 54) (Merge (ReadZero.L 27404 405 216) (Merge (ReadZero.L 27402 402 553) (Merge (ReadZero.L 27400 395 33) (Merge (ReadZero.L 27398 392 19) (Merge (ReadZero.L 27396 390 37) (Merge (ReadZero.L 27393 387 498) (Merge (ReadZero.L 27391 385 173) (Merge (ReadZero.L 27389 383 1021) (Merge (ReadZero.L 27387 382 244) (Merge (ReadZero.L 27385 380 761) (Merge (ReadZero.L 27382 379 161) (Merge (ReadZero.L 27380 377 77) (Merge (ReadZero.L 27378 365 95) (Merge (ReadZero.L 27376 360 435) (Merge (ReadZero.L 27374 360 66) (Merge (ReadZero.L 27372 359 68) (Merge (ReadZero.L 27370 358 44) (Merge (ReadZero.L 27368 357 218) (Merge (ReadZero.L 27366 356 66) (Merge (ReadZero.L 27364 355 174) (Merge (ReadZero.L 27361 352 31) (Merge (ReadZero.L 27359 348 124) (Merge (ReadZero.L 27357 345 184) (Merge (ReadZero.L 27355 342 273) (Merge (ReadZero.L 27353 338 143) (Merge (ReadZero.L 27351 332 115) (Merge (ReadZero.L 27349 327 170) (Merge (ReadZero.L 27347 323 835) (Merge (ReadZero.L 27345 320 11) (Merge (ReadZero.L 27343 312 117) (Merge (ReadZero.L 27341 307 187) (Merge (ReadZero.L 27339 304 260) (Merge (ReadZero.L 27337 301 43) (Merge (ReadZero.L 27335 296 787) (Merge (ReadZero.L 27333 296 49) (Merge (ReadZero.L 27330 294 18) (Merge (ReadZero.L 27328 287 380) (Merge (ReadZero.L 27326 286 402) (Merge (ReadZero.L 27324 285 94) (Merge (ReadZero.L 27322 279 491) (Merge (ReadZero.L 27320 278 621) (Merge (ReadZero.L 27318 277 14) (Merge (ReadZero.L 27316 270 334) (Merge (ReadZero.L 27314 269 439) (Merge (ReadZero.L 27312 268 377) (Merge (ReadZero.L 27309 268 16) (Merge (ReadZero.L 27307 267 583) (Merge (ReadZero.L 27305 265 12) (Merge (ReadZero.L 27303 250 1032) (Merge (ReadZero.L 27301 250 81) (Merge (ReadZero.L 27299 247 108) (Merge (ReadZero.L 27297 222 217) (Merge (ReadZero.L 27295 218 234) (Mask (ReadZero.L 27293 210 7) 0 (Tap 26968 64 (Some 0) 197 291))
 (Mask (ReadZero.L 27294 210 8) 1 (Tap 26968 64 (Some 1) 197 291)))
 (Mask (ReadZero.L 27296 210 9) 2 (Tap 26968 64 (Some 2) 197 291)))
 (Mask (ReadZero.L 27298 210 10) 3 (Tap 26968 64 (Some 3) 197 291)))
 (Mask (ReadZero.L 27300 210 11) 4 (Tap 26968 64 (Some 4) 197 291)))
 (Mask (ReadZero.L 27302 210 12) 5 (Tap 26968 64 (Some 5) 197 291)))
 (Mask (ReadZero.L 27304 210 13) 6 (Tap 26968 64 (Some 6) 197 291)))
 (Mask (ReadZero.L 27306 211 0) 7 (Tap 26968 64 (Some 7) 197 291)))
 (Mask (ReadZero.L 27308 211 1) 8 (Tap 26968 64 (Some 8) 197 291)))
 (Mask (ReadZero.L 27311 211 2) 9 (Tap 26968 64 (Some 9) 197 291)))
 (Mask (ReadZero.L 27313 211 3) 10 (Tap 26968 64 (Some 10) 197 291)))
 (Mask (ReadZero.L 27315 211 4) 11 (Tap 26968 64 (Some 11) 197 291)))
 (Mask (ReadZero.L 27317 211 5) 12 (Tap 26968 64 (Some 12) 197 291)))
 (Mask (ReadZero.L 27319 211 6) 13 (Tap 26968 64 (Some 13) 197 291)))
 (Mask (ReadZero.L 27321 211 7) 14 (Tap 26968 64 (Some 14) 197 291)))
 (Mask (ReadZero.L 27323 211 8) 15 (Tap 26968 64 (Some 15) 197 291)))
 (Mask (ReadZero.L 27325 211 9) 16 (Tap 26968 64 (Some 16) 197 291)))
 (Mask (ReadZero.L 27327 211 10) 17 (Tap 26968 64 (Some 17) 197 291)))
 (Mask (ReadZero.L 27329 212 0) 18 (Tap 26968 64 (Some 18) 197 291)))
 (Mask (ReadZero.L 27332 212 1) 19 (Tap 26968 64 (Some 19) 197 291)))
 (Mask (ReadZero.L 27334 212 2) 20 (Tap 26968 64 (Some 20) 197 291)))
 (Mask (ReadZero.L 27336 212 3) 21 (Tap 26968 64 (Some 21) 197 291)))
 (Mask (ReadZero.L 27338 212 4) 22 (Tap 26968 64 (Some 22) 197 291)))
 (Mask (ReadZero.L 27340 212 5) 23 (Tap 26968 64 (Some 23) 197 291)))
 (Mask (ReadZero.L 27342 212 6) 24 (Tap 26968 64 (Some 24) 197 291)))
 (Mask (ReadZero.L 27344 212 7) 25 (Tap 26968 64 (Some 25) 197 291)))
 (Mask (ReadZero.L 27346 212 8) 26 (Tap 26968 64 (Some 26) 197 291)))
 (Mask (ReadZero.L 27348 212 9) 27 (Tap 26968 64 (Some 27) 197 291)))
 (Mask (ReadZero.L 27350 212 10) 28 (Tap 26968 64 (Some 28) 197 291)))
 (Mask (ReadZero.L 27352 213 0) 29 (Tap 26968 64 (Some 29) 197 291)))
 (Mask (ReadZero.L 27354 213 1) 30 (Tap 26968 64 (Some 30) 197 291)))
 (Mask (ReadZero.L 27356 213 2) 31 (Tap 26968 64 (Some 31) 197 291)))
 (Mask (ReadZero.L 27358 213 3) 32 (Tap 26968 64 (Some 32) 197 291)))
 (Mask (ReadZero.L 27360 213 4) 33 (Tap 26968 64 (Some 33) 197 291)))
 (Mask (ReadZero.L 27363 213 5) 34 (Tap 26968 64 (Some 34) 197 291)))
 (Mask (ReadZero.L 27365 213 6) 35 (Tap 26968 64 (Some 35) 197 291)))
 (Mask (ReadZero.L 27367 213 7) 36 (Tap 26968 64 (Some 36) 197 291)))
 (Mask (ReadZero.L 27369 213 8) 37 (Tap 26968 64 (Some 37) 197 291)))
 (Mask (ReadZero.L 27371 213 9) 38 (Tap 26968 64 (Some 38) 197 291)))
 (Mask (ReadZero.L 27373 213 10) 39 (Tap 26968 64 (Some 39) 197 291)))
 (Mask (ReadZero.L 27375 214 0) 40 (Tap 26968 64 (Some 40) 197 291)))
 (Mask (ReadZero.L 27377 214 1) 41 (Tap 26968 64 (Some 41) 197 291)))
 (Mask (ReadZero.L 27379 214 2) 42 (Tap 26968 64 (Some 42) 197 291)))
 (Mask (ReadZero.L 27381 214 3) 43 (Tap 26968 64 (Some 43) 197 291)))
 (Mask (ReadZero.L 27384 214 4) 44 (Tap 26968 64 (Some 44) 197 291)))
 (Mask (ReadZero.L 27386 214 5) 45 (Tap 26968 64 (Some 45) 197 291)))
 (Mask (ReadZero.L 27388 214 6) 46 (Tap 26968 64 (Some 46) 197 291)))
 (Mask (ReadZero.L 27390 214 7) 47 (Tap 26968 64 (Some 47) 197 291)))
 (Mask (ReadZero.L 27392 214 8) 48 (Tap 26968 64 (Some 48) 197 291)))
 (Mask (ReadZero.L 27395 214 9) 49 (Tap 26968 64 (Some 49) 197 291)))
 (Mask (ReadZero.L 27397 214 10) 50 (Tap 26968 64 (Some 50) 197 291)))
 (Mask (ReadZero.L 27399 215 0) 51 (Tap 26968 64 (Some 51) 197 291)))
 (Mask (ReadZero.L 27401 215 1) 52 (Tap 26968 64 (Some 52) 197 291)))
 (Mask (ReadZero.L 27403 215 2) 53 (Tap 26968 64 (Some 53) 197 291)))
 (Mask (ReadZero.L 27405 215 3) 54 (Tap 26968 64 (Some 54) 197 291)))
 (Mask (ReadZero.L 27407 215 4) 55 (Tap 26968 64 (Some 55) 197 291)))
 (Mask (ReadZero.L 27409 215 5) 56 (Tap 26968 64 (Some 56) 197 291)))
 (Mask (ReadZero.L 27411 215 6) 57 (Tap 26968 64 (Some 57) 197 291)))
 (Mask (ReadZero.L 27413 215 7) 58 (Tap 26968 64 (Some 58) 197 291)))
 (Mask (ReadZero.L 27415 215 8) 59 (Tap 26968 64 (Some 59) 197 291)))
 (Mask (ReadZero.L 27417 215 9) 60 (Tap 26968 64 (Some 60) 197 291)))
 (Mask (ReadZero.L 27419 215 10) 61 (Tap 26968 64 (Some 61) 197 291)))
 (Mask (ReadZero.L 27421 216 0) 62 (Tap 26968 64 (Some 62) 197 291)))
 (Mask (ReadZero.L 27423 216 1) 63 (Tap 26968 64 (Some 63) 197 291)))] (Mask (ReadZero.L 0 0 0) 0 (Tap 0 1 None 0 0)).
Definition pages:=[133;145;146;147;148;149;150;151;156;160;161;162;163;179;180;181;182;183;184;185;190;193;195;196;197;210;211;212;213;214;215;216;218;222;247;250;265;267;268;269;270;277;278;279;285;286;287;294;296;301;304;307;312;320;323;327;332;338;342;345;348;352;355;356;357;358;359;360;365;377;379;380;382;383;385;387;390;392;395;402;405;409;415;416;418;419;426;429;433;436;440]%nat.


Local Definition page_mask := Eval vm_compute in
  let zs := map Z.of_nat pages in
  map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O pages))).
Local Lemma verify_fast v :
  verify (cache pages) 165 current 64 v =
  verify (ResultCheck.cache page_mask) 165 current 64 v.
Proof.
  induction v;cbn [verify].
  - unfold proper_n,shape_b,drives_b. now rewrite !cache_ok,!ResultCheck.cache_ok.
  - rewrite IHv1,IHv2. unfold drives_b. now rewrite cache_ok,ResultCheck.cache_ok.
Qed.
Lemma checked : let f:=cache pages in forallb (fun i=>verify f 165 current 64 (ports i)) (seq 0 3)=true.
Proof.
  assert (E:(let f:=ResultCheck.cache page_mask in
      forallb (fun i=>verify f 165 current 64 (ports i)) (seq 0 3))=true)
    by (vm_compute;reflexivity).
  cbv zeta in *. rewrite forallb_forall in *. intros i I.
  rewrite verify_fast. exact (E i I).
Qed.
Lemma pins i : (i<3)%nat -> verify (cache pages) 165 current 64 (ports i)=true.
Proof. intro I. exact (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 3 0 i) ltac:(lia))). Qed.
Lemma turn d st i : observed d st -> (i<3)%nat -> hit st (ports i) 127 ->
 exists k, (k<64)%nat /\ route st (ports i) k /\ data st (current k) 127.
Proof.
 intros H I. exact (proj2 (recover _ _ H pages 165 current 64 127 (ports i)
  ltac:(auto) ltac:(lia) (fun j J=>proj1 (row j J)) (pins i I))).
Qed.
End StqFastTypeAmoIssue.
