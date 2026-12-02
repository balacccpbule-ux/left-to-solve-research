param(
    [string]$MathlibProject = (Join-Path $PSScriptRoot '../.oma/formal-conjectures'),
    [string]$Lake = (Join-Path $PSScriptRoot '../.oma/lean-4.33.1-windows/bin/lake.exe')
)

$ErrorActionPreference = 'Stop'
$sourceDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot 'lean')).Path
$projectDir = (Resolve-Path -LiteralPath $MathlibProject).Path
$lakePath = (Get-Command $Lake).Source
$buildDir = [IO.Directory]::CreateDirectory((Join-Path $PSScriptRoot ('../.oma/mo485413-' + [guid]::NewGuid()))).FullName
$savedPath = $env:PATH
$savedLeanPath = $env:LEAN_PATH
Push-Location -LiteralPath $projectDir
try {
    $env:PATH = (Split-Path $lakePath) + [IO.Path]::PathSeparator + $savedPath
    $env:LEAN_PATH = $buildDir
    if ($savedLeanPath) { $env:LEAN_PATH += [IO.Path]::PathSeparator + $savedLeanPath }
    foreach ($module in 'Angle', 'ProjectionWitness', 'TracePowers') {
        $src = Join-Path $sourceDir "$module.lean"
        $out = Join-Path $buildDir "$module.olean"
        & $lakePath env lean "--root=$sourceDir" -o $out $src
        if ($LASTEXITCODE -ne 0) { throw "Lean failed on $module (exit $LASTEXITCODE)." }
    }
}
finally {
    Pop-Location
    $env:PATH = $savedPath
    $env:LEAN_PATH = $savedLeanPath
    foreach ($module in 'Angle', 'ProjectionWitness', 'TracePowers') {
        $out = Join-Path $buildDir "$module.olean"
        if (Test-Path -LiteralPath $out) { Remove-Item -LiteralPath $out }
    }
    if (-not (Get-ChildItem -Force -LiteralPath $buildDir)) { Remove-Item -LiteralPath $buildDir }
}
