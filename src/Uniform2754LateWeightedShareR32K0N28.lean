import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K0N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,28,32⟩
def factors := Factors.ofNum 5394 10245 6096

private def p32 : Recipe := ⟨0,65537,0xd1923347955714b00d141c29faaac10900d3923347955714b00d341c29faaac10900d5923347955714b00d541c29faaac10900d7923347955714b00d741c29faaac10900d9923347955714b00d941c29faaac10900db923347955714b00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨594,65538,0xd7ca0696d003d1100d7cb72ef817286e00d7cc623a57b868d00d7fd7279e34692700d9046933ec2664200d907a6caab791de00d725459f47d2d5500d781079644eeb2000d7b2d4cabaad37200db2eec8bc0647da00d7242e31f82116c00db84b04cee1321900d7756c537c5052300dbe68f399e4c97d00d7cd054193f9c1b00dd23216e067a86f00d909b53811aeaf000dd36a596a1d070400d7d14f69537217b00db9e9732ccc831e00cf966bc5008a22800d7cb9304a9477b600d7ccff5d5ab631300d7cdeea830fc13200d7ff5cbd2d1ca9d00d9055e5591116fd00d9089bec506429900d72770f857a8a2800d78332ef54c47f300d7b50023ca8304600d99e06e5d067ad200d72513fff8e771b00db09dad12a430f700d7769e55ac6532100db4d26fb59a51c800d7ce91af6d3d6c100db8f10f5ac9e41900d90aaa59b699baa00dba782d6b9f2e7b00d7d37ac26347e4e00db0527d6bb6e94e00cfb6685bbf7de69⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨752,65538,0xd7b333cce090df100d7b5fc6cbc7b58e0000000000000000000d749f85cc22ccf500d75613e8c391d380000000000000000000d320802a5ef61b400d3d1107596bb0cf00dd0238859d103d200d7d2fea52f218d200dd082d513fe471000d7d8b7f6e5ac5b700dbfed0d8a2e862500d7b7e374dba293900dbbe1a44612793c00d75ddd7337ccccf00db28407a0bdcc2a00d528eafb556270a00d3bf9f3bc8c07b100cb69e79f9c27fe10000000000000000000d7b69437d9a1b5a00d7b95f226c1f9cb0000000000000000000d74cfc92a0774b300d75921f2208c3130000000000000000000d3278cd6ea6270d00d3d8c8309eec42400db65ca76b9f3bb000d7d626b6778733900db6ed55b0989cab00d7dc15c9a17c6fe00db637a939d4b9e600d7bb47ba448f7e800db377870fb2cae800d760f1b8d2f22ba00d99d867deccdf3700d52cfb30ebbfe9900d328f18445a435800cb390ea818de5f3⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨383,72247,0xd5dea27d10cec9f000000000000000000000000000000000000d514fec9f128d1b000000000000000000000000000000000000cf891667c61485300dbaf14b6ee5be9b00d773b84e15f8a1e00db7a91f9533872b00d7402ac73c11b5900db307538befabbd00d5e29dab78f06d800d9a77f9fb8cfcd100d521bc240505f7600d79c8301d74f2aa00d14357b2194f3bd00cfaa1d81594fd6000c5f3afa4da72f93000000000000000000000000000000000000d5e487833e68c16000000000000000000000000000000000000d51891c848766d8000000000000000000000000000000000000cf8aa3772c815ae00db2d7a881d5e3f000d777d8f48cb026900db09bc895ac348b00d743e2106f308a100d9ace71273ea63c00d5e889f56370d2e00d92bd85a6cbe3dd00d525664dd36bdee00d725008393b985300d14528d2efc9fa800cf21c41307f8a8500c5dca5ac4c6b15b⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨520,79706,0xd948f89661042eb00d589c23e58f04cf00d9051ceacb3e77600d52ef1bff4d861300d772d5c97c4c01700d388b10ad4a016100d5bbb83548917de00d181b8813b79ac100d35b6469a42dff300cd151dfd7e212f000c9d85b8a4ab2ca000c1738f21a747949⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨593,85617,0xcfea191931184e300cff7fe6cc75995200d1008f633a75ad600cd4fb13211a226100cd863c483eac2c800cda550422b14ffc36c511071be67c28900c7bd46264c6983b00c9346bab938641e00d789d0674bc716200d33e7d45edc08ca00d71fbd859ebba1400d1c262a770a22ad00d57065ebf78a7c200d103ab41ecb797a00d380540e946e64500cdb908d5f1a0fe900cfe827eaa11871a00c968ebbcc541b6100c71540cb1bf3a6100bd9dc92ed2cfc5100cfeb5380c61743f00cff938d45c588af00d1012c9704f528300cd50f0be783ea0000cd877bd4a548a6900cda68fce91b179d36c519cca3d72a11a00c7c01077bbdde1a00c935d0d44b4070d00d716ad22de611c700d33f22b8085208700d599940f799ee5600d1c3563b813a5a100d50781b9b3f4c3700d1044875b73712700d3158bc8cd240e000cdba4862583d78b00cf6805079a9d79700c96a50e57cfbe5100c59180d239ea1b800bda196087643b2b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨676,89938,0xcd2b4a15724cf3d00cd339b4f3811b3e0000000000000000000c995a8dff92f61a00c9d4f4ede0209a10000000000000000000c18a8c727e0eac200c508be2bc87afbb00d51024c49b1d39000cfaf9d2b2b225f100d37a21e2c5899e100cf21690b831b37100d1ca21daecc719300cd3963b97cf4d9300cfca116a63c268700c9ff1f2b1638e9f00cd2ad9bf469022a00c5937fe1844232900c33e0c83c39848600b9cadcbdb178b420000000000000000000cd2cd3c5172ff7500cd3528a17f6fe210000000000000000000c998655fa9b46fa00c9d7cb0bdcf19830000000000000000000c195c2213bb944000c50b78959270f4200d3827ee968fd68400cfb17b78861a77900d30e249fcc7304200cf22b8d485471c000d148c2b7ca2df0800cd3af385cd54c2f00cf4b4b119d5028e00cb0102c55e18cf000cbb5d34d0e66d8600c5967d9f314a0ae00c1d0a1a862064d200b9cdfd16c6a0665⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨718,92364,0xc966326f6351b28000000000000000000000000000000000000c5f8e42b85fe26e000000000000000000000000000000000000bf35a13444efb7a00d154acdb6a6098800cd0b3a8fe4e4b2700cfcd14e022fdb9c00cb5cd2da85e3a9200cf0fac5121003b500c96e375d0ccb39d00cd08a62ad639a1b00c71d7c7db43fd7100c94e13ecc72b91600c168d2703c7061e00bf59fa900f6f25e00b598df330ca6cf2000000000000000000000000000000000000c96905410ece55e000000000000000000000000000000000000c5fdc365a10b6ea000000000000000000000000000000000000bf3e12c8cfe57cb00cfe4bccab8b15ed00cd0d0f715a0de1b00cf4a0a336b70b4300cb5f5266b8fd8df00cd868c638f198b100c97111d43d9181300cb7f3951d88c8e700c720071e837d95800c7e96d3cf4fe70000c16d7d05ed6ccac00bdfc399421754eb00b59dc20d0d08e6e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨781,93962,0xcd1f96d7bf9fc1b00c93d7c9e6ac5b8a00cb804f73f662f6400c795d7681fff10e00c9ba92994e5871900c59b1608c1333ee00c79e9f43a74eb0700c324ae6803e1f6700c3db140f9a744ee00bbe17b0b86ef05c00b9d34a8c3841fd500b10fff85db65fe8⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨587,95884,0xc18a2a58b3a4b8700c198b64e3fe265a00c1a2441874c5bb400bda1a78a9bd0dcf00bdf46da90fea0af00bf11cbc023b757f36b51cb42ce22f23800b794ecb5ff0192300b914fc35e769ad700c9cc62def5b1bea00c5638ec9100a9b700c92a123c05e3d0200c3b8f77b6a64f4c00c748006144d913200c1a8c6655272f0f00c51c44343ec7e2000bf20c2905014bc800c10fc93a0b4429800b942980443ef27600b707996504a25f100ad62e9d500d2afa00c1903c6e02c72ff00c19ec8638f04dd100c1a8562dc3e832c00bdab9ed47f3837000bdfe64f2f35165100bf16c765156b05036b549eb5c7d4134900b7a34616094576a00b91c28e5ec8b9fb00cd1e64813256d1f00c567d6403ab477400cb72d7afad53eeb00c3be7d4bfa8735600c9981479042812500c1aed87aa19568700c761aadb001baeb00bf25be3541c869900c35223dab7044da00b949c4b4491119b00b947f4582e4403400ad748f7c2ea02c6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨822,97606,0xbd9608edb97856400bda4b30775140470000000000000000000b9ba349cbb3462300bb0973e708d97fc0000000000000000000b19743a905d605a00b3ee3c80dc9420d00c5e8db8c6b87ea500c176b834addccda00c536f346291818000bfc83a513538c9900c3506ffcbef287700bdaeef0a074662b00c12455f779270ad00bb271cc80fed86400bd370aeac323c6d00b5715dd6493766700b32cecc204a753d00a99ad4c9e70ba1c0000000000000000000bda388c8242d65400bdb256d2047c6470000000000000000000b9d06e4c0881af400bb14f7038dbe6cd0000000000000000036b31257e9439cec400b50c97478fad28400c9301a9319e44c900c1806c2e2d0a5cb00c782ddaaca2079c00bfd4d233f43ee2600c5a29353f390bd900bdbcab5095ac2de00c36bb4f4643b12d00bb32e0ca057dea200bf82fb1513c802d00b5883118d3d9b4400b576648f62ca2dc00a9efa0bb4deedc5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨958,98299,0xb9ad4d0b5f2e8d3000000000000000000000000000000000000b7026e0745d8949000000000000000000000000000000000000af3ae8c122c403400c1f89be742ae1a600bd81a08bc7f382b00c13f33acf5196cf00bbd35fa86dce83600bf58de7f775864500b9b985f97c6335500bd2e9fd06b7e34200b72d84df4a03a3b00b94f79713b9c62c00b15496bbf7092ac00af485924a1ee2fb00a57be2fb80685f9000000000000000000000000000000000000b9c4d13a6532fa5000000000000000000000000000000000000b716aeaa1064a87000000000000000000000000000000000000afa56ce15c5a87000c539e6fb9c3ace200bd921bd1fd87c9400c38d21caaef022300bbe8f71ee1e62f800c1ad10d195fb78c00b9d14ee18158d4500bf7881d4cdbc83c00b7429fa8978609f00bba1609760aa10d00b180d9170348a2500b19882e81376d6400a5ecd47d6014dcd⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1199,98499,0xc141a49eafe2b8700b9a40be20a2381300bf9605903af423d00b7febfc3575d62900bdb4caef95ad91700b5e494c308f868900bb79b8bd1f4434300b34298dc7f7fdcc00b78d84dfe9d564500ad3f096a92dcc2800ad76ff8c2b3a2ff00a19c0280b55c47a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨709,121177,0xb3d1793a668185700b3e50dcfbdae14b00b3f1e9eed06fb5000af935dad9275bd000afe279d17fbe11100b107c69b168b5ce36a5f43b484d1221600a95cd82e995d55900a9dee6add9bbd9b00bf30472d1e1ab6700b95a2a826992eb600bd37f8936cce78900b7527d4370ee79900bb0d42b9bf9b74800b3faacd5470b45c00b772ba6eaed67b400b11613d93116bb200b32d255a77e9e7500ab173f981dd8d5700a900f7a1d5a31a0009de8747085ff178⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,118160,0xafcc1c0131804b700afde57d7fa6e27b0000000000000000000abac48572eb31ed00ad00b24a089ae380000000000000000000a34e73a86e3e26e00a59ceb9d7e6aee800bb15b93686d1c4900b53a2d6e50470c800b9240c77d0d30c800b33bb3faf0b290200b704b34aecad94f00afeb17f56be2b8300b37b251ef02625500ad1d266999da82a00af5c9553aeaec9300a738b5d4409dc8100a510742cca4e11e009b0abba6d43bbf7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨321,116247,0xabe07b29ec13bd1000000000000000000000000000000000000a7f2360a5a9e79f0000000000000000000000000000000000009ff0519adfd1b3a00b70a66218c92ea000b12d6b0dbe7d2ed00b51d42680ada40f00af352feeab30a2900b3051abf02221b400abeef92a98f2fa600af8780d3f0205a900a9228d51db9ce9300ab763903347fc7100a3167278c303a8200a121eb084e5bd970095d9f4d6cfdc459⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨356,115308,0xb30ae9c0aa3fdf100ad2cbf62281ee7700b11fece068fd87d00ab36c519e1db8d900af08d57e3d46cdd00a7f1f0d991414c200ab885d5ad2de45300a513881fef5a6f500a75f7ed70a38d0a009d6d5590a70bf33009d05722d5e85bcc009136d4862cf9714⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨315,115995,0xa3be1a4aa3d1df700a3cfb90d9f0cb2000a3db4b97aa0fd39009f7fb92e7feaa99009fcda5aca5dbc88009ffa0c0dadade193695940ad40f0964500992da49cc501dde00999ebc1d01d4cfc00af0ffd647559bb500a92f1b79b5913f100ad227c1cb6a300600a7350718c442a7000ab0569a5ee9852600a3e32df358e17ab00a7713aeba69e01b00a10b1c5fff6002000a32073dcc02e69f0099e3f2ac3e8494f0097a75d95cfb2e48008d97f73501f8588⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨257,117003,0x9fbc68554801f91009fcd720ec7408d500000000000000000009b8d020db5af860009bdfc0994257f09000000000000000000093236abf2dcb6e40095695ff5482fb2700ab0ff63e5914da900a52bb1c4915f92b00a9204475761ef5100a32f766e5b9d17b00a702aa2c85e6a69009fd9593700b66c400a3743a60c119d1c009d0b8eaede4234f009f464936f5eb73a009710eb04f5291de0093ef08bdb63f26b0089d0622214a54bd⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨282,117260,0x9bcbd14aa54835a00000000000000000000000000000000000097c838323cd5b880000000000000000000000000000000000008fb96efc0f4371e00a70f910c8df97aa00a12927087486fc600a51fc01eeb31c9e009f2d47104564a2400a30388b356be0b3009bd9965ce4b9749009f7b5efd58943e200990be95100557a2009b5bc54b8b9cb830091eb83f32f2cd2500910c1987dcc2f410085a65ab9ecb87e0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨308,117382,0xa312327a6f3c6ee009d29e5d9b81797000a122302ef4c43fd009b2daa48575fbca009f04fd3453c25ab0097d74c2d953e011009b78114797ea93c0093f797d115d5484009746c874e35c5ed008d48cb42efd8583008bec17ef368db6500811cb4054c8c03d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨250,118416,0x93a33c6f739b7df0093b3e9d71ef37470093bedddd064dd7f008f613652eb86a8e008fa86c631cf72e2008fd0ffa0e503b5e36857d9bd48ad95fb008914184603b6c69008979e01560fa5ea009f15d34226cb0c800992a8841f660f91009d227eda5d4d9ec009729c3e86d010860099fef203958a8b30093c65439bafb2a600976038a539c1d18008feabeffd70bdb100930e2fae889a44b0089b82a74c28999b00879aea000fb8902007d87a78e1f5b807⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨198,119340,0x8fa19ff9ba2e297008fb1ae934738cdf00000000000000000008b703c268abe149008bbc0e2c80439dc00000000000000000368318afa27279f8100854fb8e130a7cf8009b135f86bab4cd300952527a5b49354700991e2f2df2f0b2a009322fb844fbce3a0095f7700e7f01874008fbce699c7e8cb6009363861376cb726008beec72f3cd2f17008f33998d9249c1a0085f69ae841b23860083ea6334717d0540079c3c619da19545⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨227,119343,0x8bb19213b62f2b100000000000000000000000000000000000087aa5d71df5ad170000000000000000000000000000000000007fac6716e1b2f5a009711535e315056c00912198e69bd0d4f00951ca924858d3fe008f20a0e9a9384910091f906a041f27c2008bbe875e9efed83008f6bc4c855c3bbc0087f38892fe0c7ac008b4a8be8db662740081cd1958375a35900810b69339ef7a3d0075a03ebd6bab1b0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,119202,0x9313453a3ab52a5008d223a7c303fc8600911f045e313a23a008b21a54c65f9999008dfd3d8d9b936f50087bee2f9e7faa34008b6ae1cc079283b0083dab1007d27c9f00873a4ac2a91dd51007d40064e999b2b4007bdec34d4be8c2a00711dc308c0d2223⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,119777,0x838c314bd2e736c00839b54f3c4d8d8c0083a56f5ec6a8708007f4ef06fb2efba9007f8fae7921a1114007fb4481e633f16600750e336436a88570077f7defa37e634a00795850d5f76e1ca008f11613bee5571c00891f2fd831ca003008d1a4d508d3f11700871ae90b560414a0089eb504487a1e580083ac202d5e85c3200874fac6abb558e8007fcb487c4157de9008300a83812fa427007992e85354c694f0075b08aa632981bb0067188df48ab6f89⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,120344,0x7f7b241cff7dab4007f89dd0719b8a7700000000000000000007b44d0a29e21063007b8a79f9737439300000000000000000006f9c67cc413ca2e0073f779042c931a8008b03be0dd57a71500850ff0ccba6eecb00890b242c24432a800830b1012fda853c0085d113604cc911e007f94044c6714b1d008343e9ef313041c007bb853cb1ae81a7007f0f414c67b0845007594b90b2d552b4006beb4bfe3594abc005d78cba9d8311fb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,120314,0x7b74a216af38a3d0000000000000000000000000000000000007756f02164507590000000000000000000000000000000000006b96600334367220085eb89230e0bc52008101545adecafcf0083fa2151176328d007dfa7434191eb750081ba292b1baaccd007b802ac11d5f26c007f35f17a949a8df0077995075e39afb6007b0632aa2024c37007124c8d86c5cf500061980a1e40783e500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,120502,0x81d0c7ae1735847007be650b49cf6745007fdcf72934e6cfd0079dc2dad5f1b806007d9c45e3ba9414e00776213e35178e7f007b17050cc5c1319007352149a3d5c81c0075a082fc78dbea40067d84822bc2b3e40000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,122171,0x7309f69a9beac1900731a55930992cfc0073239a83f228948006d3f1ce30fdb103006db24d2d34e718e006deb02d08086144005f23c91954bad9d006364cf54c751f900063e87695d1fd498007dade4e515fe6100077bf210a349a826007bb03d0343ca57d0075aa2f267bb127e0079651c14b60048a007329eb63a98e6790075b5d263c60924a006f076b2de93327e006fc7115c2aac21900651b25ddd01f60a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,124753,0x6db2fe8048c8ecd006dcd4e1dc2a9a70000000000000000000067cc4a28d53c0ab00694e2ee6a03f59b000000000000000000059b7920b240048b005f6fee63b18eecc0079774deb2618229007382c7ae90a3a130077708bc5595e970007166c68a0e4d3a0007526d952ea47b29006ddeb6ab8ef489d00715f17e3466c01e00698e3462bf97877006b8580b8ddbb686006123f92933ed2e80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,126995,0x69626beb8bd4ed3000000000000000000000000000000000000638cd1043dd99c500000000000000000000000000000000000055c545771e6af7d007537cd695e867be006f3ecdc9f580c3000732c580abe7b4d4006d2162a88c52adb006fd4b83829468e40069749cb37efbf63006d108baf287f0a200651dedb22110cdf006740c22103595f0005bb7da72bc88d0f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,128990,0x6ff169a008941bf0069f90a478d03be6006dd6a9ad0aa360d0067c0f47e8165b74006b656d77de71e3b0065151c9cd7505fd00678de649fc87c0a005f6182a9522f76f0061cb3270c7d313400530ef0101bdcbbb0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling27 : ℕ := 274252246490944825906971894361172161881952078924360093002926
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 304035375486606906504467500193662684497973604513412622663540
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound27
end Fast.ShareR32K0N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
